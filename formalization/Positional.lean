import Parity

namespace CGES.Pos
variable {V : Type}

structure Arena (V : Type) where
  edge : V → V → Prop
  owner : V → Bool
  pr : V → Nat
  total : ∀ x, ∃ y, edge x y

def player (k : Nat) : Bool := decide (k % 2 = 1)
variable (G : Arena V)
def Wins (x : Path V) (p : Bool) :=
  ∃ k, player k = p ∧ (∀ t, ∃ j ≥ t, G.pr (x j) = k) ∧
    ∃ t, ∀ j ≥ t, G.pr (x j) ≤ k

theorem prepend (x : Path V) (p : Bool) (n : Nat)
    (h : Wins G (fun j => x (n+j)) p) : Wins G x p := by
  obtain ⟨k,e,hit,t,b⟩ := h
  refine ⟨k,e,?_,n+t,?_⟩
  · intro j
    obtain ⟨i,hi,eq⟩ := hit j
    exact ⟨n+i,by omega,eq⟩
  · intro j hj
    have := b (j-n) (by omega)
    dsimp at this
    rwa [show n+(j-n) = j by omega] at this

-- A certificate uses one selector for both owners, constrained only
-- where the owner wins. Exits from R have fixed terminal winners.
def Step (w : V → Bool) (s : V → V) (x y : V) :=
  G.edge x y ∧ (G.owner x = w x → y = s x)

structure Cert (R : V → Prop) (w : V → Bool) (s : V → V) : Prop where
  legal : ∀ x, R x → G.edge x (s x)
  closed : ∀ x y, R x → Step G w s x y → w y = w x
  win : ∀ x : Path V, (∀ n, R (x n)) →
    (∀ n, Step G w s (x n) (x (n+1))) → Wins G x (w (x 0))

def Solved (R : V → Prop) (b : V → Bool) :=
  ∃ w s, (∀ x, ¬ R x → w x = b x) ∧ Cert G R w s

theorem constant {R w s} (c : Cert G R w s) (x : Path V)
    (inside : ∀ n, R (x n)) (steps : ∀ n, Step G w s (x n) (x (n+1)))
    (n : Nat) : w (x n) = w (x 0) := by
  induction n with
  | zero => rfl
  | succ k ih => exact (c.closed _ _ (inside k) (steps k)).trans ih

-- Glue a closed region C to a recursively solved remainder.
theorem glue (R C : V → Prop) (b w : V → Bool) (s : V → V)
    (outside : ∀ x, ¬ R x → w x = b x)
    (trap : ∀ x y, C x → Step G w s x y → R y → C y)
    (c : Cert G C w s)
    (rest : Solved G (fun x => R x ∧ ¬ C x) w) : Solved G R b := by
  classical
  obtain ⟨v,t,ext,d⟩ := rest
  let f := fun x => if C x then s x else t x
  have same (x : V) (h : C x) : v x = w x := ext x (fun a => a.2 h)
  have old (x y : V) (h : C x) (a : Step G v f x y) : Step G w s x y := by
    simpa [Step,f,h,same x h] using a
  have new (x y : V) (h : ¬ C x) (a : Step G v f x y) : Step G v t x y := by
    simpa [Step,f,h] using a
  have cl (x y : V) (r : R x) (a : Step G v f x y) : v y = v x := by
    by_cases h : C x
    · have e := old x y h a
      rw [same x h,← c.closed _ _ h e]
      exact ext y (fun i => i.2 (trap x y h e i.1))
    · exact d.closed _ _ ⟨r,h⟩ (new x y h a)
  refine ⟨v,f,fun x h => (ext x (fun i => h i.1)).trans (outside x h),?_,cl,?_⟩
  · intro x r
    by_cases h : C x
    · simpa [f,h] using c.legal x h
    · simpa [f,h] using d.legal x ⟨r,h⟩
  · intro x ins st
    by_cases hits : ∃ n, C (x n)
    · obtain ⟨n,hn⟩ := hits
      have tail (j : Nat) : C (x (n+j)) := by
        induction j with
        | zero => exact hn
        | succ k ih => exact trap _ _ ih (old _ _ ih (st _)) (ins _)
      have eq (k : Nat) : v (x k) = v (x 0) := by
        induction k with
        | zero => rfl
        | succ j ih => exact (cl _ _ (ins j) (st j)).trans ih
      rw [← eq n,same _ hn]
      exact prepend G x _ n (c.win _ tail (fun j => old _ _ (tail j) (st _)))
    · have no := fun n h => hits ⟨n,h⟩
      exact d.win x (fun n => ⟨ins n,no n⟩) (fun n => new _ _ (no n) (st n))

theorem add_vertex (R : V → Prop) (z : V) (w : V → Bool) (s : V → V)
    (top : ∀ x, R x → G.pr x ≤ G.pr z)
    (parity : player (G.pr z) = w z)
    (leg : G.edge z (s z))
    (cl : ∀ y, Step G w s z y → w y = w z)
    (c : Cert G (fun x => R x ∧ x ≠ z) w s) :
    Cert G R w s := by
  have closed (x y : V) (r : R x) (h : Step G w s x y) : w y = w x := by
    by_cases e : x = z
    · subst x; exact cl _ h
    · exact c.closed _ _ ⟨r,e⟩ h
  refine ⟨?_,closed,?_⟩
  · intro x r
    by_cases e : x = z
    · subst x; exact leg
    · exact c.legal x ⟨r,e⟩
  · intro x ins st
    have eq (n : Nat) : w (x n) = w (x 0) := by
      induction n with
      | zero => rfl
      | succ k ih => exact (closed _ _ (ins k) (st k)).trans ih
    by_cases tail : ∃ t, ∀ j ≥ t, x j ≠ z
    · obtain ⟨t,ht⟩ := tail
      rw [← eq t]
      exact prepend G x _ t (c.win (fun j => x (t+j))
        (fun j => ⟨ins _, ht _ (by omega)⟩) (fun j => st _))
    · have hit (t : Nat) : ∃ j ≥ t, x j = z := by
        exact Classical.byContradiction fun h => tail ⟨t,fun j hj e => h ⟨j,hj,e⟩⟩
      obtain ⟨j,hj,e⟩ := hit 0
      refine ⟨G.pr z,?_,?_,0,fun k _ => top _ (ins k)⟩
      · rw [← eq j,e]; exact parity
      · intro t
        obtain ⟨i,hi,ei⟩ := hit t
        exact ⟨i,hi,congrArg G.pr ei⟩

theorem maximum (l : List V) (hne : l ≠ []) :
    ∃ z ∈ l, ∀ x ∈ l, G.pr x ≤ G.pr z := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    by_cases h : l = []
    · subst l; exact ⟨a,by simp,by simp⟩
    obtain ⟨z,hz,b⟩ := ih h
    by_cases e : G.pr a ≤ G.pr z
    · refine ⟨z,by simp [hz],?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | m
      · exact e
      · exact b _ m
    · refine ⟨a,by simp,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | m
      · exact Nat.le_refl _
      · exact Nat.le_trans (b _ m) (by omega)

theorem select (w : V → Bool) (z : V) :
    ∃ a, G.edge z a ∧ ∀ y, G.edge z y → (G.owner z = w a → y = a) → w y = w a := by
  by_cases h : ∃ a, G.edge z a ∧ G.owner z = w a
  · obtain ⟨a,e,o⟩ := h
    exact ⟨a,e,fun y _ f => congrArg w (f o)⟩
  · obtain ⟨a,e⟩ := G.total z
    refine ⟨a,e,?_⟩
    intro y hy _
    have ha : G.owner z ≠ w a := fun eq => h ⟨a,e,eq⟩
    have hb : G.owner z ≠ w y := fun eq => h ⟨y,hy,eq⟩
    cases ea : w a <;> cases ey : w y <;> cases eo : G.owner z <;> simp_all

theorem solve (n : Nat) (R : V → Prop) (b : V → Bool)
    (size : ∃ l : List V, l.length ≤ n ∧ ∀ x, x ∈ l ↔ R x) : Solved G R b := by
  classical
  induction n using Nat.strongRecOn generalizing R b with
  | ind n ih =>
    obtain ⟨l,len,mem⟩ := size
    by_cases empty : l = []
    · have no (x : V) : ¬ R x := by rw [← mem,empty]; simp
      exact ⟨b,id,fun _ _ => rfl,fun x h => (no x h).elim,
        fun x _ h => (no x h).elim,fun x h => (no _ (h 0)).elim⟩
    obtain ⟨z,hz,maxi⟩ := maximum G l empty
    have rz := (mem z).mp hz
    have smaller (U : V → Prop) (sub : ∀ x, U x → R x) (no : ¬ U z)
        (b' : V → Bool) : Solved G U b' := by
      let f := fun x => decide (U x)
      have lt : (l.filter f).length < l.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨z,hz,by simp [f,no]⟩
      apply ih _ (Nat.lt_of_lt_of_le lt len) U b'
      refine ⟨_,Nat.le_refl _,fun x => ?_⟩
      simp only [List.mem_filter,f,decide_eq_true_eq,mem]
      exact ⟨And.right,fun h => ⟨sub x h,h⟩⟩
    let p := player (G.pr z)
    obtain ⟨w,s,ext,c⟩ := smaller (fun x => R x ∧ x ≠ z) (fun _ h => h.1)
      (fun h => h.2 rfl) (fun x => if x = z then p else b x)
    have wz : w z = p := by simpa using ext z (by simp)
    have outside (x : V) (h : ¬ R x) : w x = b x := by
      have ne : x ≠ z := fun e => h (e.symm ▸ rz)
      simpa [ne] using ext x (fun a => h a.1)
    obtain ⟨a,edge,choose⟩ := select G w z
    let t := fun x => if x = z then a else s x
    have tz : t z = a := by simp [t]
    have old (x y : V) (ne : x ≠ z) (h : Step G w t x y) : Step G w s x y := by
      simpa [Step,t,ne] using h
    by_cases good : w a = w z
    · refine ⟨w,t,outside,add_vertex G R z w t (fun x r => maxi x ((mem x).mpr r))
        wz.symm (tz.symm ▸ edge) ?_ ?_⟩
      · intro y h
        exact (choose y h.1 (fun e => (h.2 (e.trans good)).trans tz)).trans good
      · refine ⟨?_,fun x y h st => c.closed x y h (old x y h.2 st),?_⟩
        · intro x h
          simpa [t,h.2] using c.legal x h
        · intro x ins st
          exact c.win x ins (fun n => old _ _ (ins n).2 (st n))
    · let C := fun x => R x ∧ (x = z ∨ w x = w a)
      let v := fun x => if x = z then w a else w x
      have vz : v z = w a := by simp [v]
      have eq (x : V) (ne : x ≠ z) : v x = w x := by simp [v,ne]
      have mono (x : V) (h : C x) : v x = w a := by
        by_cases e : x = z
        · subst x; exact vz
        · exact (eq x e).trans (h.2.resolve_left e)
      have prev (x y : V) (ne : x ≠ z) (h : Step G v t x y) : Step G w s x y :=
        old x y ne ⟨h.1,fun e => h.2 (e.trans (eq x ne).symm)⟩
      have stay (x y : V) (h : C x) (st : Step G v t x y) : w y = w a := by
        by_cases e : x = z
        · subst x
          exact choose y st.1 (fun o => (st.2 (o.trans vz.symm)).trans tz)
        · exact (c.closed x y ⟨h.1,e⟩ (prev x y e st)).trans (h.2.resolve_left e)
      have away (x y : V) (h : C x) (st : Step G v t x y) : y ≠ z := by
        intro e
        subst y
        exact good (stay x z h st).symm
      refine glue G R C b v t ?_ (fun x y h st r => ⟨r,.inr (stay x y h st)⟩)
        ?_ (smaller _ (fun _ h => h.1) (fun h => h.2 ⟨rz,.inl rfl⟩) v)
      · intro x h
        exact (eq x (fun e => h (e.symm ▸ rz))).trans (outside x h)
      · refine ⟨?_,?_,?_⟩
        · intro x h
          by_cases e : x = z
          · subst x; rw [tz]; exact edge
          · simpa [t,e] using c.legal x ⟨h.1,e⟩
        · intro x y h st
          rw [eq y (away x y h st),mono x h,stay x y h st]
        · intro x ins st
          have ne (k : Nat) := away _ _ (ins k) (st k)
          rw [mono _ (ins 0),← stay _ _ (ins 0) (st 0)]
          have tail := c.win (fun k => x (k+1)) (fun k => ⟨(ins _).1,ne k⟩)
            (fun k => prev _ _ (ne k) (st (k+1)))
          apply prepend G x _ 1
          simpa only [Nat.add_comm 1] using tail

-- Histories are stored newest first, excluding the current vertex.
def past (x : Path V) : Nat → List V
  | 0 => []
  | n+1 => x n :: past x n

def HistoryWin (z : V) (p : Bool) :=
  ∃ f : List V → V → V, (∀ l v, G.edge v (f l v)) ∧
  ∀ x : Path V, x 0 = z → (∀ n, G.edge (x n) (x (n+1))) →
    (∀ n, G.owner (x n) = p → x (n+1) = f (past x n) (x n)) → Wins G x p

def Forces (s : V → V) (z : V) (p : Bool) :=
  ∀ x : Path V, x 0 = z → (∀ n, G.edge (x n) (x (n+1))) →
    (∀ n, G.owner (x n) = p → x (n+1) = s (x n)) → Wins G x p

theorem unique_winner (x : Path V) {p q : Bool} (a : Wins G x p) (b : Wins G x q) :
    p = q := by
  obtain ⟨i,ei,hi,n,bi⟩ := a
  obtain ⟨j,ej,hj,m,bj⟩ := b
  obtain ⟨u,hu,eu⟩ := hi m
  obtain ⟨v,hv,ev⟩ := hj n
  have eq : i = j := by
    have := bi v hv
    have := bj u hu
    omega
  rw [← ei,← ej,eq]

theorem force_region {w s} (c : Cert G (fun _ => True) w s) (z : V) :
    Forces G s z (w z) := by
  intro x init edges follow
  have region (n : Nat) : w (x n) = w z := by
    induction n with
    | zero => rw [init]
    | succ k ih =>
      exact (c.closed _ _ trivial ⟨edges k,fun e => follow k (e.trans ih)⟩).trans ih
  rw [← region 0]
  exact c.win x (fun _ => trivial)
    (fun n => ⟨edges n,fun e => follow n (e.trans (region n))⟩)

def duel (z : V) (f : List V → V → V) : Nat → V × List V
  | 0 => (z,[])
  | n+1 => let a := duel z f n
           (f a.2 a.1, a.1 :: a.2)

theorem no_counter (s : V → V) (legal : ∀ v, G.edge v (s v))
    (z : V) (p q : Bool) (win : Forces G s z p) (other : HistoryWin G z q) : p = q := by
  obtain ⟨f,ok,h⟩ := other
  by_cases same : p = q
  · exact same
  let g := fun l v => if G.owner v = p then s v else f l v
  let x := fun n => (duel z g n).1
  have hist (n : Nat) : (duel z g n).2 = past x n := by
    induction n with
    | zero => rfl
    | succ k ih => simp only [duel,past,ih]; rfl
  have move (n : Nat) : x (n+1) = g (past x n) (x n) := by
    rw [← hist]; rfl
  have edge (n : Nat) : G.edge (x n) (x (n+1)) := by
    rw [move]
    unfold g
    split
    · exact legal _
    · exact ok _ _
  apply unique_winner G x
  · exact win x rfl edge (fun n e => by rw [move]; simp [g,e])
  · exact h x rfl edge (fun n e => by rw [move]; simp [g,e,Ne.symm same])

-- One selector works simultaneously on both winning regions.
theorem positional_determinacy (finite : FH.Covered V) :
    ∃ (w : V → Bool) (s : V → V), (∀ v, G.edge v (s v)) ∧
      (∀ z, Forces G s z (w z)) ∧
      ∀ z p, HistoryWin G z p ↔ w z = p := by
  obtain ⟨l,hl⟩ := finite
  obtain ⟨w,s,_,c⟩ := solve G l.length (fun _ => True) (fun _ => false)
    ⟨l,Nat.le_refl _,fun x => iff_true_intro (hl x)⟩
  have legal := fun v => c.legal v trivial
  refine ⟨w,s,legal,force_region G c,?_⟩
  intro z p
  constructor
  · exact no_counter G s legal z (w z) p (force_region G c z)
  · rintro rfl
    exact ⟨fun _ => s,fun _ => legal,force_region G c z⟩

theorem memoryless (finite : FH.Covered V) (z : V) (p : Bool) :
    HistoryWin G z p ↔ ∃ s, (∀ v, G.edge v (s v)) ∧ Forces G s z p := by
  obtain ⟨w,s,leg,win,eq⟩ := positional_determinacy G finite
  constructor
  · intro h
    rw [← (eq z p).mp h]
    exact ⟨s,leg,win z⟩
  · rintro ⟨t,ht,force⟩
    exact ⟨fun _ => t,fun _ => ht,force⟩

end CGES.Pos

namespace CGES.Pos
variable {E D : Type} (R : E → D → Prop) (T : D → E → Prop)
  (pe : E → Nat) (pd : D → Nat)
  (hr : ∀ e, ∃ d, R e d) (ht : ∀ d, ∃ e, T d e)

def alternating (hr : ∀ e, ∃ d, R e d) (ht : ∀ d, ∃ e, T d e) : Arena (Sum E D) where
  edge
    | .inl e, .inr d => R e d
    | .inr d, .inl e => T d e
    | _, _ => False
  owner := Sum.elim (fun _ => true) (fun _ => false)
  pr := Sum.elim pe pd
  total := by
    rintro (e|d)
    · obtain ⟨a,h⟩ := hr e
      exact ⟨.inr a,h⟩
    · obtain ⟨a,h⟩ := ht d
      exact ⟨.inl a,h⟩

theorem finite_sum (he : FH.Covered E) (hd : FH.Covered D) : FH.Covered (Sum E D) := by
  obtain ⟨l,h⟩ := he
  obtain ⟨r,k⟩ := hd
  refine ⟨l.map Sum.inl ++ r.map Sum.inr,?_⟩
  rintro (e|d)
  · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨e,h e,rfl⟩))
  · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨d,k d,rfl⟩))

-- Bridge from individual vertices to the two priorities per round in Parity.
theorem paired (G : Arena E) (x : Path E) :
    Wins G x true ↔ PG.MaxOdd (fun n => G.pr (x (2*n))) (fun n => G.pr (x (2*n+1))) := by
  unfold Wins PG.MaxOdd player
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨k,hk,hit,N,h⟩
    refine ⟨k,hk,?_,N,fun n hn => ⟨h _ (by omega),h _ (by omega)⟩⟩
    intro t
    obtain ⟨j,hj,e⟩ := hit (2*t)
    refine ⟨j/2,by omega,?_⟩
    by_cases b : j % 2 = 0
    · left; rwa [show 2*(j/2) = j by omega]
    · right; rwa [show 2*(j/2)+1 = j by omega]
  · rintro ⟨k,hk,hit,N,h⟩
    refine ⟨k,hk,?_,2*N,?_⟩
    · intro t
      obtain ⟨j,hj,e|e⟩ := hit t
      · exact ⟨2*j,by omega,e⟩
      · exact ⟨2*j+1,by omega,e⟩
    · intro n hn
      obtain ⟨a,b⟩ := h (n/2) (by omega)
      by_cases e : n % 2 = 0
      · rwa [show 2*(n/2) = n by omega] at a
      · rwa [show 2*(n/2)+1 = n by omega] at b

theorem product_memoryless {Q : Type} {m : Nat} (M : PG.Monitor E Q m)
    (he : FH.Covered E) (hd : FH.Covered D) (hq : FH.Covered Q)
    (left : ∀ e, ∃ d, PG.first M R e d)
    (right : ∀ d : PG.Vertex D Q m, ∃ e, PG.second T d e) :
    let G := alternating (PG.first M R) (PG.second T)
      (fun e => e.2.2.val) (fun d => d.2.2.val) left right
    ∀ z p, HistoryWin G z p ↔ ∃ s, (∀ v, G.edge v (s v)) ∧ Forces G s z p := by
  intro G z p
  exact memoryless G (finite_sum (PG.finite_vertex he hq m) (PG.finite_vertex hd hq m)) z p

end CGES.Pos
