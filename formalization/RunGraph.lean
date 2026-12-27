import SafeTransitions

namespace CGES.RG
open FH
variable {H M P Q : Type}

structure STS (H M P : Type) where
  start : H
  label : H → P → Bool
  out : H → List (M × H)

-- Transition-based nondeterministic Büchi, including multiple initial states.
structure NBA (Q P : Type) where
  initials : List Q
  edges : Q → (P → Bool) → List (Q × Bool)

abbrev State (Q H : Type) := Q × H
abbrev Guard (Q H M : Type) := State Q H → M → Bool
def free : Guard Q H M := fun _ _ => true

variable (T : STS H M P) (B : NBA Q P) (allow : Guard Q H M)

def starts : List (State Q H) :=
  if (T.out T.start).isEmpty then [] else B.initials.map (fun q => (q,T.start))

-- As in RunGraph.java, retain destination and acceptance, hiding the move.
-- Lists are interpreted by membership, so duplicates do not affect paths.
def transitions (u : State Q H) : List (State Q H × Bool) :=
  ((T.out u.2).filter (fun e => allow u e.1)).flatMap fun e =>
    (B.edges u.1 (T.label u.2)).map fun r => ((r.1,e.2),r.2)

theorem start_iff (u : State Q H) :
    u ∈ starts T B ↔ u.1 ∈ B.initials ∧ u.2 = T.start ∧ T.out T.start ≠ [] := by
  rcases u with ⟨q,h⟩
  by_cases e : T.out T.start = []
  · simp [starts,e]
  · unfold starts
    rw [if_neg (fun k => e (List.isEmpty_iff.mp k))]
    simp [e]
    constructor
    · rintro ⟨a,ha,rfl,rfl⟩; exact ⟨ha,rfl⟩
    · rintro ⟨ha,eq⟩; exact ⟨q,ha,rfl,eq.symm⟩

theorem edge_iff (u v : State Q H) (c : Bool) :
    (v,c) ∈ transitions T B allow u ↔
      (∃ a, (a,v.2) ∈ T.out u.2 ∧ allow u a = true) ∧
      (v.1,c) ∈ B.edges u.1 (T.label u.2) := by
  rcases v with ⟨q,h⟩
  unfold transitions
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨⟨a,t⟩,ha,hb⟩
    obtain ⟨⟨r,d⟩,hr,e⟩ := List.mem_map.mp hb
    change ((r,t),d) = ((q,h),c) at e
    cases e
    exact ⟨⟨a,List.mem_filter.mp ha⟩,hr⟩
  · rintro ⟨⟨a,ha⟩,hr⟩
    exact ⟨(a,h),List.mem_filter.mpr ha,List.mem_map.mpr ⟨(q,c),hr,rfl⟩⟩

def Inf (c : Path Bool) := ∀ n, ∃ j ≥ n, c j = true
def SafeRun (x : Path H) (a : Path M) :=
  x 0 = T.start ∧ ∀ n, (a n,x (n+1)) ∈ T.out (x n)
def BuchiRun (w : LTL.Word P) (q : Path Q) (c : Path Bool) :=
  q 0 ∈ B.initials ∧ ∀ n, (q (n+1),c n) ∈ B.edges (q n) (w n)
def Accepts (w : LTL.Word P) :=
  ∃ q c, BuchiRun B w q c ∧ Inf c

def Walk (u : Path (State Q H)) (c : Path Bool) :=
  u 0 ∈ starts T B ∧ ∀ n, (u (n+1),c n) ∈ transitions T B allow (u n)

theorem project (u : Path (State Q H)) (c : Path Bool) (h : Walk T B allow u c) :
    (∃ a, SafeRun T (Prod.snd ∘ u) a ∧ ∀ n, allow (u n) (a n) = true) ∧
    BuchiRun B (T.label ∘ (Prod.snd ∘ u)) (Prod.fst ∘ u) c := by
  have init := (start_iff T B _).mp h.1
  have e := fun n => (edge_iff T B allow _ _ _).mp (h.2 n)
  have pick := fun n => Classical.choose_spec (e n).1
  exact ⟨⟨fun n => Classical.choose (e n).1,⟨init.2.1,fun n => (pick n).1⟩,
    fun n => (pick n).2⟩,init.1,fun n => (e n).2⟩

theorem lift_run (x : Path H) (a : Path M) (q : Path Q) (c : Path Bool)
    (safe : SafeRun T x a) (run : BuchiRun B (T.label ∘ x) q c)
    (guard : ∀ n, allow (q n,x n) (a n) = true) :
    Walk T B allow (fun n => (q n,x n)) c := by
  refine ⟨(start_iff T B _).mpr ⟨run.1,safe.1,?_⟩,fun n =>
    (edge_iff T B allow _ _ _).mpr ⟨⟨a n,safe.2 n,guard n⟩,run.2 n⟩⟩
  intro e
  have mem := safe.2 0
  rw [safe.1,e] at mem
  contradiction

def Accepted (x : Path H) :=
  ∃ u c, Walk T B allow u c ∧ Inf c ∧ Prod.snd ∘ u = x

theorem language (x : Path H) :
    Accepted T B free x ↔ (∃ a, SafeRun T x a) ∧ Accepts B (T.label ∘ x) := by
  constructor
  · rintro ⟨u,c,h,inf,rfl⟩
    obtain ⟨⟨a,sa,_⟩,run⟩ := project T B free u c h
    exact ⟨⟨a,sa⟩,_,c,run,inf⟩
  · rintro ⟨⟨a,sa⟩,q,c,run,inf⟩
    exact ⟨_,c,lift_run T B free x a q c sa run (fun _ => rfl),inf,rfl⟩

theorem restricted_sound (x : Path H) (h : Accepted T B allow x) :
    Accepted T B free x := by
  obtain ⟨u,c,walk,inf,rfl⟩ := h
  obtain ⟨⟨a,sa,_⟩,run⟩ := project T B allow u c walk
  exact (language T B _).mpr ⟨⟨a,sa⟩,_,c,run,inf⟩

inductive Reach : State Q H → Prop where
  | start {u} : u ∈ starts T B → Reach u
  | step {u v c} : Reach u → (v,c) ∈ transitions T B allow u → Reach v

theorem walk_reachable (u : Path (State Q H)) (c : Path Bool)
    (h : Walk T B allow u c) (n : Nat) : Reach T B allow (u n) := by
  induction n with
  | zero => exact .start h.1
  | succ k ih => exact .step ih (h.2 k)

def edgeList (vs : List (State Q H)) :=
  vs.flatMap fun u => (transitions T B allow u).map (Prod.mk u)

theorem listed_edges (vs : List (State Q H)) (u v : State Q H) (c : Bool) :
    (u,v,c) ∈ edgeList T B allow vs ↔ u ∈ vs ∧ (v,c) ∈ transitions T B allow u := by
  unfold edgeList
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨z,hz,h⟩
    obtain ⟨e,he,eq⟩ := List.mem_map.mp h
    cases eq
    exact ⟨hz,he⟩
  · rintro ⟨hu,he⟩
    exact ⟨u,hu,List.mem_map.mpr ⟨_,he,rfl⟩⟩

def FiniteGraph : Prop :=
  Covered (State Q H) ∧
  ∃ vs : List (State Q H), (∀ u, u ∈ vs ↔ Reach T B allow u) ∧
    ∀ u v c, (u,v,c) ∈ edgeList T B allow vs ↔
      Reach T B allow u ∧ (v,c) ∈ transitions T B allow u ∧ Reach T B allow v

theorem finite_graph (hh : Covered H) (hq : Covered Q) : FiniteGraph T B allow := by
  classical
  have full := pairCover hq hh
  refine ⟨full,?_⟩
  obtain ⟨l,all⟩ := full
  let vs := l.filter fun u => decide (Reach T B allow u)
  have mem (u) : u ∈ vs ↔ Reach T B allow u := by simp [vs,all]
  refine ⟨vs,mem,?_⟩
  intro u v c
  rw [listed_edges,mem]
  exact ⟨fun h => ⟨h.1,h.2,.step h.1 h.2⟩,fun h => ⟨h.1,h.2.1⟩⟩

section CGES
open SafeTS
variable {I S A V K : Type} {m : Nat}
  (d : Verify.Input V) (b : Basis P) (g : Game I S A) (L : S → P → Bool)
  (φ : I → LTL P) (v : I → Prop)
  (out : Node b I S → List ((I → A) × Node b I S))
  (entries : Node b I S → (I → A) → List (K × V))

noncomputable def certified : STS (Node b I S) (I → A) P where
  start := initial b g φ
  label h := L h.1
  out h := extract d (out h) (entries h)

theorem finite_cges (guard : Guard Q (Node b I S) (I → A))
    (hs : Covered S) (hi : Covered I) (hq : Covered Q) :
    FiniteGraph (certified d b g L φ out entries) B guard :=
  finite_graph _ _ _ (pairCover hs (funCover hi (tableCover b) (fun _ => false))) hq

-- Exact language contract for the external NBA translation.
def Recognizes (Φ : LTL P) :=
  ∀ w, Accepts B w ↔ LTL.Sat w 0 Φ ∧ ∀ i, (LTL.Sat w 0 (φ i) ↔ v i)

variable [DecidableEq I] [DecidableEq V] (ok : Verify.check d = true)
    (D : PG.Monitor (PG.Letter P I) K m) (decode : V → PV b I S A K m)
    (index : Exact b g L φ v D decode out entries)

def Protected (p : Path S) (a : Path (I → A)) :=
  HG.Run g a p ∧ ∀ n k z,
    Entry b g L φ v D decode (decorate b L φ p n) (a n) k z →
    Pos.HistoryWin (Verify.arena d ok) z true

include index in
theorem safe_iff (x : Path (Node b I S)) (a : Path (I → A)) :
    SafeRun (certified d b g L φ out entries) x a ↔
    ∃ p, x = decorate b L φ p ∧ Protected d b g L φ v ok D decode p a := by
  have step := fun n => extraction d ok b g L φ v D decode out entries index
    (x n) (x (n+1)) (a n)
  constructor
  · rintro ⟨init,st⟩
    let p : Path S := fun n => (x n).1
    have facts := fun n => (step n).mp (st n)
    have run : HG.Run g a p :=
      ⟨congrArg Prod.fst init, fun n =>
        ⟨(facts n).1,congrArg Prod.fst (facts n).2.1.symm⟩⟩
    have eq := unique_run b g L φ p a run x init (fun n => (facts n).2.1.symm)
    refine ⟨p,eq,run,?_⟩
    intro n
    rw [← eq]
    exact (facts n).2.2
  · rintro ⟨p,rfl,run,safe⟩
    have lifted := FH.lift_run b g L φ a p run
    exact ⟨lifted.1,fun n => (step n).mpr ⟨(run.2 n).1,(lifted.2 n).symm,safe n⟩⟩

-- Per-path soundness and completeness, before any lasso extraction.
include index in
theorem correct (Φ : LTL P) (nba : Recognizes B φ v Φ)
    (goals : ∀ i p, g.goal i p ↔ LTL.Sat (L ∘ p) 0 (φ i))
    (spec : ∀ p, g.spec p ↔ LTL.Sat (L ∘ p) 0 Φ)
    (x : Path (Node b I S)) :
    Accepted (certified d b g L φ out entries) B free x ↔
    ∃ p a, x = decorate b L φ p ∧ Protected d b g L φ v ok D decode p a ∧
      g.spec p ∧ Matches g v p := by
  rw [language]
  constructor
  · rintro ⟨⟨a,h⟩,acc⟩
    obtain ⟨p,rfl,safe⟩ := (safe_iff d b g L φ v out entries ok D decode index _ _).mp h
    obtain ⟨global,localGoals⟩ := (nba (L ∘ p)).mp acc
    exact ⟨p,a,rfl,safe,(spec p).mpr global,fun i => (goals i p).trans (localGoals i)⟩
  · rintro ⟨p,a,rfl,safe,global,pay⟩
    exact ⟨⟨a,(safe_iff d b g L φ v out entries ok D decode index _ _).mpr
      ⟨p,rfl,safe⟩⟩,(nba (L ∘ p)).mpr
      ⟨(spec p).mp global,fun i => (goals i p).symm.trans (pay i)⟩⟩

include index in
theorem nonempty_iff (Φ : LTL P) (nba : Recognizes B φ v Φ)
    (goals : ∀ i p, g.goal i p ↔ LTL.Sat (L ∘ p) 0 (φ i))
    (spec : ∀ p, g.spec p ↔ LTL.Sat (L ∘ p) 0 Φ) :
    (∃ x, Accepted (certified d b g L φ out entries) B free x) ↔
    ∃ p a, Protected d b g L φ v ok D decode p a ∧ g.spec p ∧ Matches g v p := by
  have eq := correct B d b g L φ v out entries ok D decode index Φ nba goals spec
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨p,a,_,ha⟩ := (eq x).mp h
    exact ⟨p,a,ha⟩
  · rintro ⟨p,a,h⟩
    exact ⟨_,(eq _).mpr ⟨p,a,rfl,h⟩⟩

end CGES
end CGES.RG
