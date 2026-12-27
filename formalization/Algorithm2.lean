import Algorithm1

namespace CGES.Algorithm2
open FH FM Numbering Algorithm1
noncomputable section
open Classical
variable {U I S A : Type} [DecidableEq I] (g : Game I S A) (v : I → Prop)
  (F : Machine U I S A)

-- The memory is retained even when two displayed lasso positions coincide.
abbrev State (U S I : Type) := U × S × (I → Bool)
abbrev Move (I A : Type) := I → A
def start : State U S I := (F.init,g.start,SG.flags (fun i => ¬ v i))
def main (x : State U S I) := F.output x.1 x.2.1
def next (x : State U S I) (s : S) : State U S I :=
  (F.update x.1 s,s,SG.flags fun i => x.2.2 i = true ∧
    ∃ a, g.allowed i x.2.1 a ∧ g.step x.2.1 (replace (main F x) i a) = s)

-- Unobservable changes are represented by the prescribed edge.
def Edge (x : State U S I) (a : Move I A) (y : State U S I) :=
  y = next g F x (g.step x.2.1 a) ∧
  (a = main F x ∨ (g.step x.2.1 a ≠ g.step x.2.1 (main F x) ∧
    ∃ i c, x.2.2 i = true ∧ g.allowed i x.2.1 c ∧ a = replace (main F x) i c))

theorem deterministic {x y z : State U S I} {a b : Move I A}
    (h : Edge g F x a y) (k : Edge g F x b z)
    (same : g.step x.2.1 a = g.step x.2.1 b) : y = z :=
  h.1.trans ((congrArg (next g F x) same).trans k.1.symm)

theorem deviation {x y : State U S I} {a : Move I A}
    (h : Edge g F x a y) (diff : a ≠ main F x) :
    y.2.1 ≠ g.step x.2.1 (main F x) ∧ ∃ i, y.2.2 i = true ∧
      a i ≠ main F x i ∧ ∀ j, j ≠ i → a j = main F x j := by
  obtain ⟨step,i,c,old,leg,rfl⟩ := h.2.resolve_left diff
  rw [h.1]
  refine ⟨step,i,?_,?_,?_⟩
  · simp only [next,SG.flag]; exact ⟨old,c,leg,rfl⟩
  · intro eq
    apply diff
    funext j
    by_cases e : j = i
    · subst j; exact eq
    · simp [replace,e]
  · intro j e; simp [replace,e]

def graph (xs : List (State U S I)) (all : ∀ x, x ∈ xs) : Spec (State U S I) where
  all := xs
  cover := all
  seed x := x = start g v F
  edge x y := ∃ a, Edge g F x a y
  owner _ := true
  priority _ := 0

variable (xs : List (State U S I)) (all : ∀ x, x ∈ xs)
  (moves : List (Move I A)) (ma : ∀ a, a ∈ moves)
local notation "G" => graph g v F xs all

def ports (x : State U S I) :=
  (moves.map fun a => (a,next g F x (g.step x.2.1 a))).filter
    fun e => decide (Edge g F x e.1 e.2)

include ma in
theorem ports_exact (x y : State U S I) (a : Move I A) :
    (a,y) ∈ ports g F moves x ↔ Edge g F x a y := by
  simp only [ports,List.mem_filter,decide_eq_true_eq,List.mem_map]
  exact ⟨And.right,fun h => ⟨⟨a,ma a,Prod.ext rfl h.1.symm⟩,h⟩⟩

def atTime (p : Path S) (n : Nat) : State U S I :=
  (F.mem p n,p n,SG.flags fun i => Suspect g v F.profile p i n)

theorem advance (p : Path S) (n : Nat) :
    next g F (atTime g v F p n) (p (n+1)) = atTime g v F p (n+1) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [next,atTime,SG.flag,Suspect,Compatible,main,Machine.move]

def Trace (p : Path S) (a : Path (Move I A)) :=
  atTime g v F p 0 = start g v F ∧ ∀ n,
    atTime g v F p n ∈ vertices G ∧
    (a n,atTime g v F p (n+1)) ∈ ports g F moves (atTime g v F p n)

include ma in
theorem trace_of (p : Path S) (a : Path (Move I A)) (init : p 0 = g.start)
    (steps : ∀ n, Edge g F (atTime g v F p n) (a n) (atTime g v F p (n+1))) :
    Trace g v F xs all moves p a := by
  have st : atTime g v F p 0 = start g v F := Prod.ext rfl (Prod.ext init rfl)
  refine ⟨st,fun n => ⟨(exact_vertices G _).mpr ?_,(ports_exact g F moves ma _ _ _).mpr (steps n)⟩⟩
  induction n with
  | zero => exact .start st
  | succ n ih => exact .next ih ⟨_,steps n⟩

include ma in
theorem follows (p : Path S) :
    Trace g v F xs all moves p (moveAt F.profile p) ↔ Outcome g F.profile p := by
  constructor
  · intro t
    refine ⟨congrArg (fun x : State U S I => x.2.1) t.1,fun n => ?_⟩
    have e := (ports_exact g F moves ma _ _ _).mp (t.2 n).2
    exact congrArg (fun x : State U S I => x.2.1) e.1.symm
  · intro h
    apply trace_of g v F xs all moves ma _ _ h.1
    intro n
    refine ⟨?_,Or.inl rfl⟩
    exact (advance g v F p n).symm.trans (congrArg _ (h.2 n).symm)

-- Keep every observable unilateral label, including actions of an
-- already suspected player in the punishment part.
def label (p : Path S) (i : I) (τ : Strategy S A) (n : Nat) :=
  if p (n+1) = g.step (p n) (moveAt F.profile p n) then moveAt F.profile p n
  else moveAt (replace F.profile i τ) p n

include ma in
theorem punish (p : Path S) (ne : Nash g F.profile p) (pay : Matches g v p)
    (i : I) (lose : ¬ v i) (τ : Strategy S A) (legal : Legal g i τ)
    (q : Path S) (dev : Outcome g (replace F.profile i τ) q) :
    Trace g v F xs all moves q (label g F q i τ) ∧
    (∀ n, (atTime g v F q n).2.2 i = true) ∧ ¬ g.goal i q := by
  have pers := (persistent_iff g v F.profile q ne.2.1 dev.1 i).mpr ⟨lose,τ,legal,dev⟩
  have mask : ∀ n, (atTime g v F q n).2.2 i = true := by
    intro n; simp only [atTime,SG.flag]; exact pers n
  refine ⟨?_,mask,fun win => lose ((pay i).mp (ne.2.2 i τ legal q dev win))⟩
  apply trace_of g v F xs all moves ma _ _ dev.1
  intro n
  unfold label
  split
  next eq => exact ⟨(advance g v F q n).symm.trans (congrArg _ eq),Or.inl rfl⟩
  next diff =>
    refine ⟨(advance g v F q n).symm.trans (congrArg _ (dev.2 n).symm),
      Or.inr ⟨?_,i,τ n (prefixAt q n),mask n,legal n (prefixAt q n),move_replace _ _ _ _ _⟩⟩
    exact fun e => diff ((dev.2 n).symm.trans e)

omit [DecidableEq I] in
theorem finiteStates (hu : Covered U) (hs : Covered S) (hi : Covered I) :
    Covered (State U S I) :=
  pairCover hu (pairCover hs (funCover hi ⟨[true,false],by intro i; cases i <;> simp⟩ false))

include ma in
theorem total_correctness (p : Path S) (ne : Nash g F.profile p)
    (pay : Matches g v p) (global : g.spec p) :
    Stops (adj G) xs.length ∧
    (∀ x, x ∈ vertices G ↔ Reach G x) ∧
    (∀ x ∈ vertices G, ∀ a y, (a,y) ∈ ports g F moves x ↔
      Edge g F x a y ∧ y ∈ vertices G) ∧
    (∀ q, Trace g v F xs all moves q (moveAt F.profile q) ↔ q = p) ∧
    Matches g v p ∧ g.spec p ∧
    ∀ i, ¬ v i → ∀ τ, Legal g i τ → ∀ q, Outcome g (replace F.profile i τ) q →
      Trace g v F xs all moves q (label g F q i τ) ∧
      (∀ n, (atTime g v F q n).2.2 i = true) ∧ ¬ g.goal i q := by
  refine ⟨stops _ xs all,exact_vertices G,?_,?_,pay,global,
    punish g v F xs all moves ma p ne pay⟩
  · intro x hx a y
    rw [ports_exact g F moves ma]
    exact ⟨fun h => ⟨h,(exact_vertices G y).mpr (.next ((exact_vertices G x).mp hx)
      ⟨a,h⟩)⟩,And.left⟩
  · intro q
    rw [follows g v F xs all moves ma]
    exact ⟨fun h => outcome_unique g F.profile q p h ne.1,fun e => e.symm ▸ ne.1⟩

-- Total extension for histories outside the displayed reachable fragment.
def read : (n : Nat) → Hist S n → State U S I
  | 0, h => (F.init,h 0,SG.flags (fun i => ¬ v i))
  | n+1, h => next g F (read n (fun j => h j.castSucc)) (h (Fin.last _))

def profile : Profile I S A := fun i n h => main F (read g v F n h) i

theorem recover : profile g v F = F.profile := by
  have mem : ∀ n (h : Hist S n), (read g v F n h).1 = F.read n h := by
    intro n
    induction n with
    | zero => intro h; rfl
    | succ n ih =>
      intro h
      simp only [read,next,Machine.read,ih]
  funext i n h
  simp only [profile,main,Machine.profile,mem]
  cases n <;> rfl

theorem preserves (p : Path S) (ne : Nash g F.profile p) :
    Nash g (profile g v F) p := by rw [recover]; exact ne

-- Hide the intermediate Adam vertex. The next parity vertex must be a
-- response to the chosen proposal, with the observed public state.
open SafeTS
variable {P J K V : Type} {m : Nat} (b : Basis P) (L : S → P → Bool)
  (D : PG.Monitor (PG.Letter P I) K m) (d : Verify.Input V)
  (decode : V → PV b I S A K m) (C : Clock J) (H : J → Node b I S)
  (plan : J → I → A) (fallback : S → I → A)
local notation "ctrl" => controller b g L v D d decode C H plan fallback

theorem bypass {x y : State (Memory J K V) S I} {a : Move I A} {z t : V}
    (edge : Edge g ctrl x a y) (src : x.1 = .inr z) (dst : y.1 = .inr t) :
    ReplyAt b d decode z y.2.1 t := by
  rw [edge.1] at dst ⊢
  simp only [next,controller,src,jump] at dst
  split at dst
  next h =>
    have eq := Sum.inr.inj dst
    subst t
    exact Classical.choose_spec h
  next => contradiction

theorem enter {x y : State (Memory J K V) S I} {a : Move I A} {j : J} {k : K} {t : V}
    (edge : Edge g ctrl x a y) (src : x.1 = .inl (j,k)) (dst : y.1 = .inr t) :
    y.2.1 ≠ g.step (H j).1 (plan j) ∧ EntryAt b g L v D decode H plan j k y.2.1 t := by
  rw [edge.1] at dst ⊢
  simp only [next,controller,src,jump] at dst
  split at dst
  · contradiction
  next diff =>
    split at dst
    next h =>
      have eq := Sum.inr.inj dst
      subst t
      exact ⟨diff,Classical.choose_spec h⟩
    next => contradiction

-- Project only for display. Different hidden memories can give different
-- successors of the same visible lasso position.
def display (x : State (Memory J K V) S I) : Sum J V :=
  x.1.elim (fun jk => .inl jk.1) Sum.inr

def build (hu : Covered U) (hs : Covered S) (hi : Covered I) (ha : Covered A) (a₀ : A) :=
  let states := finiteStates hu hs hi
  let nodes := vertices (graph g v F (enum states) (covers states))
  nodes.map fun x => (x,ports g F (enum (funCover hi ha a₀)) x)

theorem finite_build (hu : Covered U) (hs : Covered S) (hi : Covered I)
    (ha : Covered A) (a₀ : A) :
    let states := finiteStates hu hs hi
    let spec := graph g v F (enum states) (covers states)
    Stops (adj spec) (enum states).length ∧
    ∀ x a y, (∃ row, (x,row) ∈ build g v F hu hs hi ha a₀ ∧ (a,y) ∈ row) ↔
      Reach spec x ∧ Edge g F x a y := by
  intro states spec
  refine ⟨stops _ _ (covers states),?_⟩
  intro x a y
  let mc := funCover hi ha a₀
  constructor
  · rintro ⟨r,h,e⟩
    obtain ⟨z,hz,eq⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨(exact_vertices spec _).mp hz,(ports_exact g F (enum mc) (covers mc) _ _ _).mp e⟩
  · rintro ⟨hx,e⟩
    exact ⟨_,List.mem_map.mpr ⟨x,(exact_vertices spec x).mpr hx,rfl⟩,
      (ports_exact g F (enum mc) (covers mc) _ _ _).mpr e⟩
end
end CGES.Algorithm2
