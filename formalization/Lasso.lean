import RunGraph
namespace CGES.Lasso
variable {V : Type}
abbrev Tape (V : Type) := List (V × Bool)
abbrev Item (V : Type) := V × Tape V
variable (E : V → List (V × Bool))

-- Each tape cell stores the source and the mark of its outgoing edge.
inductive Segment : V → Tape V → V → Prop where
  | nil (x) : Segment x [] x
  | cons {x y z c l} : (y,c) ∈ E x → Segment y l z → Segment x ((x,c)::l) z

theorem snoc {x y z : V} {l : Tape V} {c : Bool}
    (p : Segment E x l y) (e : (z,c) ∈ E y) :
    Segment E x (l ++ [(y,c)]) z := by
  induction p with
  | nil => exact .cons e (.nil _)
  | cons h _ ih => exact .cons h (ih e)

variable [DecidableEq V]
def seen (s : List (Item V)) (v : V) := ∃ l, (v,l) ∈ s
def fresh (s : List (Item V)) (v : V) := !(s.map Prod.fst).contains v

theorem fresh_iff (s : List (Item V)) (v : V) :
    fresh s v = true ↔ ¬ seen s v := by
  simp [fresh,seen,List.mem_map,Prod.exists]

def frontier (s : List (Item V)) : List (Item V) :=
  s.flatMap fun i => (E i.1).map fun e => (e.1,i.2 ++ [(i.1,e.2)])

def grow (s : List (Item V)) : Nat → List (Item V)
  | 0 => s
  | n+1 => match (frontier E s).find? (fun i => fresh s i.1) with
    | none => s
    | some i => grow (i::s) n

def explore (n : Nat) (x : V) := grow E [(x,[])] n

theorem grow_spec (vs : List V) (cover : ∀ v, v ∈ vs) (x : V)
    (n : Nat) (s : List (Item V)) (root : seen s x)
    (valid : ∀ i ∈ s, Segment E x i.2 i.1)
    (fuel : (vs.filter (fresh s)).length < n) :
    let r := grow E s n
    seen r x ∧ (∀ i ∈ r, Segment E x i.2 i.1) ∧
      ∀ u v c, seen r u → (v,c) ∈ E u → seen r v := by
  induction n generalizing s with
  | zero => omega
  | succ k ih =>
    rw [grow]
    split
    next none =>
      refine ⟨root,valid,?_⟩
      rintro u v c ⟨l,hl⟩ e
      have mem : (v,l ++ [(u,c)]) ∈ frontier E s :=
        List.mem_flatMap.mpr ⟨(u,l),hl,List.mem_map.mpr ⟨(v,c),e,rfl⟩⟩
      exact Classical.byContradiction fun h =>
        List.find?_eq_none.mp none _ mem ((fresh_iff s v).mpr h)
    next i found =>
      have new := List.find?_some found
      have mem := List.mem_of_find?_eq_some found
      have vi : Segment E x i.2 i.1 := by
        obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp mem
        obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
        exact snoc E (valid _ hj) he
      have eq : vs.filter (fresh (i::s)) =
          (vs.filter (fresh s)).filter (fun v => decide (v ≠ i.1)) := by
        rw [List.filter_filter]
        apply List.filter_congr
        intro v _
        by_cases h : v = i.1
        · simp [fresh,h]
        · simp [fresh,List.contains_cons,h,Ne.symm h]
      have lt : (vs.filter (fresh (i::s))).length < (vs.filter (fresh s)).length := by
        rw [eq]
        exact List.length_filter_lt_length_iff_exists.mpr
          ⟨i.1,List.mem_filter.mpr ⟨cover _,new⟩,by simp⟩
      apply ih (i::s) _ _ (by omega)
      · obtain ⟨l,h⟩ := root
        exact ⟨l,List.mem_cons_of_mem _ h⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl|h
        · exact vi
        · exact valid _ h

theorem explored (vs : List V) (cover : ∀ v, v ∈ vs) (x : V) :
    let r := explore E vs.length x
    seen r x ∧ (∀ i ∈ r, Segment E x i.2 i.1) ∧
      ∀ u v c, seen r u → (v,c) ∈ E u → seen r v := by
  apply grow_spec E vs cover x _ _ ⟨[],by simp⟩
  · intro j hj
    obtain rfl := List.mem_singleton.mp hj
    exact .nil _
  · exact List.length_filter_lt_length_iff_exists.mpr ⟨x,cover x,by simp [fresh]⟩

structure Witness (V : Type) where
  start : V
  stem : Tape V
  root : V
  back : Tape V
  deriving Repr

def loop (w : Witness V) : Tape V := (w.root,true)::w.back

variable (starts : List V) (vs : List V)

def Valid (w : Witness V) :=
  w.start ∈ starts ∧ Segment E w.start w.stem w.root ∧ Segment E w.root (loop w) w.root

-- Try each reachable marked edge and search for a path back to its source.
def candidates : List (Witness V) :=
  starts.flatMap fun x => (explore E vs.length x).flatMap fun i =>
    ((E i.1).filter Prod.snd).flatMap fun e =>
      ((explore E vs.length e.1).filter (fun j => decide (j.1 = i.1))).map
        fun j => ⟨x,i.2,i.1,j.2⟩

def extract := (candidates E starts vs).head?

theorem sound (cover : ∀ v, v ∈ vs) (w : Witness V)
    (h : extract E starts vs = some w) : Valid E starts w := by
  have mem : w ∈ candidates E starts vs := List.mem_of_mem_head? h
  obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨y,c⟩,he,h⟩ := List.mem_flatMap.mp h
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  obtain ⟨edge,mark⟩ := List.mem_filter.mp he
  change c = true at mark
  subst c
  obtain ⟨path,eq⟩ := List.mem_filter.mp hj
  have back := (explored E vs cover y).2.1 j path
  rw [of_decide_eq_true eq] at back
  exact ⟨hx,(explored E vs cover x).2.1 i hi,.cons edge back⟩

omit [DecidableEq V] in
theorem repeated (cover : ∀ v, v ∈ vs) (x : Path V) (c : Path Bool) (inf : RG.Inf c) :
    ∃ i j, i < j ∧ x i = x j ∧ c i = true := by
  apply Classical.byContradiction
  intro no
  have bound (l : List V) : ∃ n, ∀ j ≥ n, c j = true → x j ∉ l := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons a l ih =>
      obtain ⟨n,hn⟩ := ih
      by_cases occurs : ∃ i, x i = a ∧ c i = true
      · obtain ⟨i,rfl,ci⟩ := occurs
        refine ⟨n+i+1,?_⟩
        intro j hj cj mem
        rcases List.mem_cons.mp mem with eq|m
        · exact no ⟨i,j,by omega,eq.symm,ci⟩
        · exact hn j (by omega) cj m
      · refine ⟨n,?_⟩
        intro j hj cj mem
        rcases List.mem_cons.mp mem with eq|m
        · exact occurs ⟨j,eq,cj⟩
        · exact hn j hj cj m
  obtain ⟨n,h⟩ := bound vs
  obtain ⟨j,hj,e⟩ := inf n
  exact h j hj e (cover _)

def Accepting (x : Path V) (c : Path Bool) :=
  x 0 ∈ starts ∧ (∀ n, (x (n+1),c n) ∈ E (x n)) ∧ RG.Inf c

theorem complete (cover : ∀ v, v ∈ vs) (x : Path V) (c : Path Bool)
    (h : Accepting E starts x c) : ∃ w, extract E starts vs = some w := by
  have reach (i j : Nat) (le : i ≤ j) : seen (explore E vs.length (x i)) (x j) := by
    have r := explored E vs cover (x i)
    induction le with
    | refl => exact r.1
    | step _ ih => exact r.2.2 _ _ _ ih (h.2.1 _)
  obtain ⟨i,j,lt,eq,mark⟩ := repeated vs cover x c h.2.2
  obtain ⟨l,hl⟩ := reach 0 i (by omega)
  obtain ⟨r,hr⟩ := reach (i+1) j lt
  rw [← eq] at hr
  have mem : (⟨x 0,l,x i,r⟩ : Witness V) ∈ candidates E starts vs := by
    exact List.mem_flatMap.mpr ⟨x 0,h.1,List.mem_flatMap.mpr ⟨(x i,l),hl,
      List.mem_flatMap.mpr ⟨(x (i+1),c i),List.mem_filter.mpr ⟨h.2.1 i,mark⟩,
      List.mem_map.mpr ⟨(x i,r),List.mem_filter.mpr ⟨hr,by simp⟩,rfl⟩⟩⟩⟩
  unfold extract
  cases e : candidates E starts vs with
  | nil => rw [e] at mem; contradiction
  | cons a l => exact ⟨a,rfl⟩

def read (l : Tape V) (z : V) (n : Nat) := (l[n]?).getD (z,false)
def cycleAt (w : Witness V) (n : Nat) := read (loop w) w.root (n % (loop w).length)
def play (w : Witness V) (n : Nat) :=
  if n < w.stem.length then read w.stem w.root n else cycleAt w (n-w.stem.length)

omit [DecidableEq V] in
theorem first {x z : V} {l : Tape V} (h : Segment E x l z) : (read l z 0).1 = x := by
  cases h <;> rfl

omit [DecidableEq V] in
theorem step {x z : V} {l : Tape V} (h : Segment E x l z) (n : Nat) (lt : n < l.length) :
    ((read l z (n+1)).1,(read l z n).2) ∈ E (read l z n).1 := by
  induction h generalizing n with
  | nil => simp at lt
  | @cons a b t flag tail e seg ih =>
    cases n with
    | zero =>
      change ((read tail t 0).1,flag) ∈ E a
      rwa [first E seg]
    | succ k => exact ih k (by simpa using lt)

omit [DecidableEq V] in
theorem end_read (l : Tape V) (z : V) : read l z l.length = (z,false) := by
  unfold read
  rw [List.getElem?_eq_none (by omega)]; rfl

omit [DecidableEq V] in
theorem cycle_zero (w : Witness V) : cycleAt w 0 = (w.root,true) := by
  simp [cycleAt,read,loop]

omit [DecidableEq V] in
theorem cycle_step (w : Witness V) (valid : Valid E starts w) (n : Nat) :
    ((cycleAt w (n+1)).1,(cycleAt w n).2) ∈ E (cycleAt w n).1 := by
  let k := (loop w).length
  have pos : 0 < k := by simp [k,loop]
  have lt := Nat.mod_lt n pos
  have e := step E valid.2.2 _ lt
  have eq : (n+1) % k = (n%k+1)%k := by rw [Nat.mod_add_mod]
  unfold cycleAt
  rw [eq]
  by_cases last : n%k+1 = k
  · rw [last,Nat.mod_self,first E valid.2.2]
    rw [last] at e
    simpa [k,end_read] using e
  · rw [Nat.mod_eq_of_lt (show n%k+1 < k by omega)]
    exact e

omit [DecidableEq V] in
theorem unfold_valid (w : Witness V) (valid : Valid E starts w) :
    Accepting E starts (Prod.fst ∘ play w) (Prod.snd ∘ play w) := by
  have stem (i : Nat) (le : i ≤ w.stem.length) :
      (play w i).1 = (read w.stem w.root i).1 := by
    by_cases h : i < w.stem.length
    · simp [play,h]
    · have eq : i = w.stem.length := by omega
      rw [eq]; simp [play,end_read,cycle_zero]
  have tail (i : Nat) (le : w.stem.length ≤ i) :
      play w i = cycleAt w (i-w.stem.length) := if_neg (by omega)
  constructor
  · change (play w 0).1 ∈ starts
    rw [stem 0 (by omega),first E valid.2.1]
    exact valid.1
  constructor
  · intro n
    change ((play w (n+1)).1,(play w n).2) ∈ E (play w n).1
    by_cases h : n < w.stem.length
    · rw [stem (n+1) h,show play w n = read w.stem w.root n from if_pos h]
      exact step E valid.2.1 n h
    · rw [tail n (by omega),tail (n+1) (by omega),
          show n+1-w.stem.length = n-w.stem.length+1 by omega]
      exact cycle_step E starts w valid _
  · intro n
    let k := (loop w).length
    have le : n ≤ n*k := by
      change n ≤ n*(w.back.length+1)
      rw [Nat.mul_add,Nat.mul_one]; omega
    refine ⟨w.stem.length+n*k,by omega,?_⟩
    change (play w _).2 = true
    rw [tail _ (by omega),Nat.add_sub_cancel_left]
    simp [cycleAt,k,loop,read]

omit [DecidableEq V] in
theorem periodic (w : Witness V) (n : Nat) (h : w.stem.length ≤ n) :
    play w (n+(loop w).length) = play w n := by
  unfold play
  rw [if_neg (by omega),if_neg (by omega),
      show n+(loop w).length-w.stem.length = n-w.stem.length+(loop w).length by omega]
  simp [cycleAt]

theorem extract_iff (cover : ∀ v, v ∈ vs) :
    (∃ w, extract E starts vs = some w) ↔ ∃ x c, Accepting E starts x c := by
  constructor
  · rintro ⟨w,h⟩
    exact ⟨_,_,unfold_valid E starts w (sound E starts vs cover w h)⟩
  · rintro ⟨x,c,h⟩
    exact complete E starts vs cover x c h

section Product
open RG
variable {H M Q P : Type} (T : STS H M P) (B : NBA Q P) (allow : Guard Q H M)
  [DecidableEq Q] [DecidableEq H] (vertices : List (State Q H))

def search := extract (transitions T B allow) (RG.starts T B) vertices

theorem search_iff (cover : ∀ u, u ∈ vertices) :
    (∃ w, search T B allow vertices = some w) ↔ ∃ x, Accepted T B allow x := by
  unfold search
  rw [extract_iff _ _ vertices cover]
  constructor
  · rintro ⟨u,c,init,edges,inf⟩
    exact ⟨_,u,c,⟨init,edges⟩,inf,rfl⟩
  · rintro ⟨x,u,c,⟨init,edges⟩,inf,_⟩
    exact ⟨u,c,init,edges,inf⟩

theorem search_sound (cover : ∀ u, u ∈ vertices)
    (w : Witness (State Q H)) (h : search T B allow vertices = some w) :
    0 < (loop w).length ∧
    Accepted T B allow (Prod.snd ∘ (Prod.fst ∘ play w)) ∧
    ∀ n ≥ w.stem.length, play w (n+(loop w).length) = play w n := by
  have v := sound (transitions T B allow) (RG.starts T B) vertices cover w h
  obtain ⟨init,edges,inf⟩ := unfold_valid _ _ w v
  exact ⟨by simp [loop],⟨_,_,⟨init,edges⟩,inf,rfl⟩,periodic w⟩

theorem search_none (cover : ∀ u, u ∈ vertices) :
    search T B allow vertices = none ↔ ¬ ∃ x, Accepted T B allow x := by
  rw [← search_iff T B allow vertices cover]
  cases search T B allow vertices <;> simp

omit [DecidableEq Q] [DecidableEq H] in
theorem finite_lasso (fin : FiniteGraph T B allow) :
    (∃ x, Accepted T B allow x) ↔
      ∃ w, Valid (transitions T B allow) (RG.starts T B) w := by
  classical
  obtain ⟨l,cover⟩ := fin.1
  constructor
  · intro h
    obtain ⟨w,hw⟩ := (search_iff T B allow l cover).mpr h
    exact ⟨w,sound _ _ l cover w hw⟩
  · rintro ⟨w,hw⟩
    obtain ⟨init,edges,inf⟩ := unfold_valid _ _ w hw
    exact ⟨_,_,_,⟨init,edges⟩,inf,rfl⟩

end Product
end CGES.Lasso

namespace CGES.Lasso
open RG FH SafeTS
variable {P I S A V K Q : Type} {m : Nat}
  [DecidableEq I] [DecidableEq V]
  (B : NBA Q P) (d : Verify.Input V) (b : Basis P) (g : Game I S A)
  (L : S → P → Bool) (φ : I → LTL P) (v : I → Prop)
  (out : Node b I S → List ((I → A) × Node b I S))
  (entries : Node b I S → (I → A) → List (K × V))
  (ok : Verify.check d = true) (D : PG.Monitor (PG.Letter P I) K m)
  (decode : V → PV b I S A K m)
  (index : Exact b g L φ v D decode out entries)

include index in
theorem cges_lasso (hs : Covered S) (hi : Covered I) (hq : Covered Q)
    (Φ : LTL P) (nba : RG.Recognizes B φ v Φ)
    (goals : ∀ i p, g.goal i p ↔ LTL.Sat (L ∘ p) 0 (φ i))
    (spec : ∀ p, g.spec p ↔ LTL.Sat (L ∘ p) 0 Φ) :
    let T := certified d b g L φ out entries
    (∃ w, Valid (transitions T B free) (RG.starts T B) w) ↔
      ∃ p a, Protected d b g L φ v ok D decode p a ∧ g.spec p ∧ Matches g v p := by
  intro T
  have fin : FiniteGraph T B free := finite_cges B d b g L φ out entries free hs hi hq
  exact (finite_lasso T B free fin).symm.trans
    (nonempty_iff B d b g L φ v out entries ok D decode index Φ nba goals spec)
end CGES.Lasso
