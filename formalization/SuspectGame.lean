import FiniteHG
namespace CGES.SG
open FH
variable {P I S A : Type} (b : Basis P)
abbrev Eve (I S : Type) := Node b I S × (I → Bool)
abbrev Adam (I S A : Type) := Eve b I S × (I → A)

variable (g : Game I S A) (L : S → P → Bool) (φ : I → LTL P)
    (v : I → Prop)
noncomputable def flags (p : I → Prop) : I → Bool := by
  classical
  exact fun i => decide (p i)

theorem flag (p : I → Prop) (i : I) : flags p i = true ↔ p i := by
  simp [flags]

noncomputable def start : Eve b I S :=
  (initial b g φ, flags (fun i => ¬ v i))

def propose (x : Eve b I S) (d : Adam b I S A) : Prop :=
  d.1 = x ∧ ∀ i, g.allowed i x.1.1 (d.2 i)

variable [DecidableEq I]
-- The observation is a successor state, not the identity of the deviator.
def respond (d : Adam b I S A) (y : Eve b I S) : Prop :=
  y.1.2 = (advance b g L d.1.1 d.2).2 ∧
  (∀ i, y.2 i = true ↔ d.1.2 i = true ∧
    ∃ a, g.allowed i d.1.1.1 a ∧ g.step d.1.1.1 (replace d.2 i a) = y.1.1) ∧
  ∃ i, y.2 i = true

theorem shrinks {d : Adam b I S A} {y : Eve b I S}
    (h : respond b g L d y) (i : I) (hy : y.2 i = true) : d.1.2 i = true :=
  ((h.2.1 i).mp hy).1

theorem compliant {x y : Eve b I S} {a : I → A}
    (h : propose b g x (x,a)) (r : respond b g L (x,a) y)
    (e : g.step x.1.1 a = y.1.1) : y.2 = x.2 := by
  funext i
  apply Bool.eq_iff_iff.mpr
  refine ⟨shrinks b g L r i, fun hi => (r.2.1 i).mpr ⟨hi,a i,h.2 i,?_⟩⟩
  have eq : replace a i (a i) = a := by
    funext j
    by_cases hj : j = i <;> simp [replace,hj]
  exact (congrArg (g.step x.1.1) eq).trans e

variable (σ : Profile I S A) (p : Path S) (x : Path (Eve b I S))
-- Adam's intermediate vertex is fixed by the proposal.
def Play : Prop :=
  x 0 = start b g φ v ∧ ∀ n,
    (x n).1.1 = p n ∧
    propose b g (x n) (x n, moveAt σ p n) ∧
    respond b g L (x n, moveAt σ p n) (x (n+1))

theorem invariant (h : Play b g L φ v σ p x) (n : Nat) (i : I) :
    (x n).2 i = true ↔ Suspect g v σ p i n := by
  induction n with
  | zero => rw [h.1]; exact flag (fun j => ¬ v j) i
  | succ k ih =>
    rw [(h.2 k).2.2.2.1 i, Suspect, Compatible]
    simp only [ih, (h.2 k).1, (h.2 (k+1)).1]

theorem project (h : Play b g L φ v σ p x) : AdamPath g v σ p := by
  constructor
  · rw [← (h.2 0).1,h.1]; rfl
  · intro n
    obtain ⟨i,hi⟩ := (h.2 n).2.2.2.2
    exact ⟨i,(invariant b g L φ v σ p x h _ i).mp hi⟩

noncomputable def trace (n : Nat) : Eve b I S :=
  (decorate b L φ p n, flags (fun i => Suspect g v σ p i n))

theorem lift_play (legal : ∀ i, Legal g i (σ i)) (h : AdamPath g v σ p) :
    Play b g L φ v σ p (trace b g L φ v σ p) := by
  constructor
  · simp [trace,decorate,start,initial,code,Suspect,h.1]
  · intro n
    refine ⟨rfl,⟨rfl,fun i => legal i n (prefixAt p n)⟩,rfl,?_,?_⟩
    · intro i
      simp only [trace, flag, Suspect, Compatible, decorate]
    · obtain ⟨i,hi⟩ := h.2 n
      exact ⟨i,(flag (fun j => Suspect g v σ p j (n+1)) i).mpr hi⟩

theorem history (h : Play b g L φ v σ p x) (n : Nat) :
    (x n).1 = decorate b L φ p n := by
  induction n with
  | zero =>
    have e := (project b g L φ v σ p x h).1
    rw [h.1]
    simp [start,initial,decorate,code,e]
  | succ k ih =>
    apply Prod.ext (h.2 (k+1)).1
    have e := (h.2 k).2.2.1
    change (x (k+1)).1.2 = (advance b g L (x k).1 (moveAt σ p k)).2 at e
    rw [e,ih]
    rfl

theorem canonical (h : Play b g L φ v σ p x) : x = trace b g L φ v σ p := by
  funext n
  apply Prod.ext (history b g L φ v σ p x h n)
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [invariant b g L φ v σ p x h n i]
  exact (flag (fun j => Suspect g v σ p j n) i).symm

theorem persistent (legal : ∀ i, Legal g i (σ i)) (h : Play b g L φ v σ p x) (i : I) :
    (∀ n, (x n).2 i = true) ↔
    ¬ v i ∧ ∃ τ, Legal g i τ ∧ Outcome g (replace σ i τ) p := by
  rw [← persistent_iff g v σ p legal (project b g L φ v σ p x h).1 i]
  exact forall_congr' (fun n => invariant b g L φ v σ p x h n i)

-- A finite descending chain of nonempty masks has a common member.
theorem witness (hi : Covered I) (h : Play b g L φ v σ p x) :
    ∃ i, ∀ n, (x n).2 i = true := by
  classical
  obtain ⟨agents,all⟩ := hi
  have earlier (i : I) (k n : Nat) (le : k ≤ n) (hn : (x n).2 i = true) :
      (x k).2 i = true := by
    induction le with
    | refl => exact hn
    | step _ ih => exact ih (shrinks b g L (h.2 _).2.2 i hn)
  apply Classical.byContradiction
  intro none
  have gone (l : List I) : ∃ n, ∀ i ∈ l, (x n).2 i ≠ true := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons i l ih =>
      obtain ⟨k,hk⟩ := ih
      have ex : ∃ n, (x n).2 i ≠ true := by
        exact Classical.byContradiction fun no =>
          none ⟨i,fun n => Classical.byContradiction fun hn => no ⟨n,hn⟩⟩
      obtain ⟨j,hj⟩ := ex
      refine ⟨max j k,?_⟩
      intro t ht ht'
      rcases List.mem_cons.mp ht with rfl | mem
      · exact hj (earlier _ _ _ (by omega) ht')
      · exact hk t mem (earlier _ _ _ (by omega) ht')
  obtain ⟨k,hk⟩ := gone agents
  obtain ⟨i,hit⟩ := (h.2 k).2.2.2.2
  exact hk i (all i) (earlier i k (k+1) (by omega) hit)

theorem play_iff (hi : Covered I) (legal : ∀ i, Legal g i (σ i)) :
    (∃ y, Play b g L φ v σ p y) ↔
    ∃ i, ¬ v i ∧ ∃ τ, Legal g i τ ∧ Outcome g (replace σ i τ) p := by
  constructor
  · rintro ⟨y,h⟩
    obtain ⟨i,hit⟩ := witness b g L φ v σ p y hi h
    exact ⟨i,(persistent b g L φ v σ p y legal h i).mp hit⟩
  · rintro ⟨i,lose,τ,valid,run⟩
    have hs := (persistent_iff g v σ p legal run.1 i).mpr ⟨lose,τ,valid,run⟩
    exact ⟨_,lift_play b g L φ v σ p legal ⟨run.1,fun n => ⟨i,hs (n+1)⟩⟩⟩

def Wins : Prop := ∀ q y, Play b g L φ v σ q y →
  ∀ i, (∀ n, (y n).2 i = true) → ¬ g.goal i q

theorem nash_iff (run : Outcome g σ p) (legal : ∀ i, Legal g i (σ i))
    (pay : Matches g v p) : Nash g σ p ↔ Wins b g L φ v σ := by
  rw [nash_iff_eve g v σ p run legal pay]
  constructor
  · intro win q y h i hs
    exact win q (project b g L φ v σ q y h) i
      (fun n => (invariant b g L φ v σ q y h n i).mp (hs n))
  · intro win q h i hs
    have hp := lift_play b g L φ v σ q legal h
    exact win q _ hp i (fun n => (invariant b g L φ v σ q _ hp n i).mpr (hs n))

theorem goal_at (sem : ∀ i q, g.goal i q ↔ LTL.Sat (L ∘ q) 0 (φ i))
    (basis_ok : ∀ i, φ i ∈ b.xs) (h : Play b g L φ v σ p x) (n : Nat) (i : I) :
    (x n).1.2 i (truth b (L ∘ p) n) = true ↔ g.goal i p := by
  rw [history b g L φ v σ p x h n, sem]
  exact code_ok b _ _ (basis_ok i) n

omit [DecidableEq I] in
theorem finite_vertices (hs : Covered S) (hi : Covered I) (ha : Covered A) (d : A) :
    Covered (Eve b I S) ∧ Covered (Adam b I S A) := by
  have he : Covered (Eve b I S) :=
    pairCover (pairCover hs (funCover hi (tableCover b) (fun _ => false)))
      (funCover hi boolCover false)
  exact ⟨he,pairCover he (funCover hi ha d)⟩

omit [DecidableEq I] in
theorem enumerate {X Y : Type} (hx : Covered X) (hy : Covered Y) (R : X → Y → Prop) :
    ∃ es : List (X × Y), ∀ u w, (u,w) ∈ es ↔ R u w := by
  classical
  obtain ⟨xs,all⟩ := pairCover hx hy
  exact ⟨xs.filter (fun z => decide (R z.1 z.2)),fun u w => by simp [all]⟩

theorem finite_edges (hs : Covered S) (hi : Covered I) (ha : Covered A) (d : A) :
    (∃ es : List (Eve b I S × Adam b I S A), ∀ u w, (u,w) ∈ es ↔ propose b g u w) ∧
    (∃ es : List (Adam b I S A × Eve b I S), ∀ u w, (u,w) ∈ es ↔ respond b g L u w) := by
  obtain ⟨he,hd⟩ := finite_vertices b hs hi ha d
  exact ⟨enumerate he hd _,enumerate hd he _⟩

theorem changed {d : Adam b I S A} {y : Eve b I S}
    (h : respond b g L d y) (diff : g.step d.1.1.1 d.2 ≠ y.1.1) (i : I) :
    y.2 i = true ↔ d.1.2 i = true ∧
      ∃ a, a ≠ d.2 i ∧ g.allowed i d.1.1.1 a ∧
        g.step d.1.1.1 (replace d.2 i a) = y.1.1 := by
  rw [h.2.1 i]
  constructor
  · rintro ⟨old,a,ok,e⟩
    refine ⟨old,a,?_,ok,e⟩
    intro eq
    have same : replace d.2 i a = d.2 := by
      funext j
      by_cases hj : j = i <;> simp [replace,hj,eq]
    rw [same] at e
    exact diff e
  · rintro ⟨old,a,_,ok,e⟩
    exact ⟨old,a,ok,e⟩

theorem synthesis :
    (∃ s q, Nash g s q ∧ Matches g v q ∧ g.spec q) ↔
    (∃ s q, Outcome g s q ∧ (∀ i, Legal g i (s i)) ∧ Matches g v q ∧
      g.spec q ∧ Wins b g L φ v s) := by
  constructor
  · rintro ⟨s,q,ne,pay,spec⟩
    exact ⟨s,q,ne.1,ne.2.1,pay,spec,(nash_iff b g L φ v s q ne.1 ne.2.1 pay).mp ne⟩
  · rintro ⟨s,q,run,legal,pay,spec,win⟩
    exact ⟨s,q,(nash_iff b g L φ v s q run legal pay).mpr win,pay,spec⟩

end CGES.SG
