import Std

namespace CGES

abbrev Path (S : Type) := Nat → S
abbrev Hist (S : Type) (n : Nat) := Fin (n+1) → S
abbrev Strategy (S A : Type) := (n : Nat) → Hist S n → A
abbrev Profile (I S A : Type) := I → Strategy S A

structure Game (I S A : Type) where
  start : S
  allowed : I → S → A → Prop
  step : S → (I → A) → S
  goal : I → Path S → Prop
  spec : Path S → Prop

variable {I S A : Type} [DecidableEq I] (g : Game I S A)
  (v : I → Prop) (σ : Profile I S A) (p : Path S)

def prefixAt (p : Path S) (n : Nat) : Hist S n := fun j => p j.val

def Legal (i : I) (τ : Strategy S A) : Prop :=
  ∀ n h, g.allowed i (h (Fin.last n)) (τ n h)

def moveAt (n : Nat) : I → A := fun i => σ i n (prefixAt p n)

def Outcome : Prop :=
  p 0 = g.start ∧ ∀ n, g.step (p n) (moveAt σ p n) = p (n+1)

def replace {B : Type} (f : I → B) (i : I) (b : B) : I → B :=
  fun j => if j = i then b else f j

def Nash : Prop :=
  Outcome g σ p ∧ (∀ i, Legal g i (σ i)) ∧
  ∀ i τ, Legal g i τ → ∀ q, Outcome g (replace σ i τ) q → g.goal i q → g.goal i p

def Matches : Prop := ∀ i, g.goal i p ↔ v i

-- Keeping the prescribed action is allowed: an unchanged observation
-- cannot rule out any current suspect.
def Compatible (i : I) (n : Nat) : Prop :=
  ∃ a, g.allowed i (p n) a ∧
    g.step (p n) (replace (moveAt σ p n) i a) = p (n+1)

def Suspect (i : I) : Nat → Prop
  | 0 => ¬ v i
  | n+1 => Suspect i n ∧ Compatible g σ p i n

theorem suspect_prefix (i : I) (n : Nat) :
    Suspect g v σ p i n ↔ ¬ v i ∧ ∀ k, k < n → Compatible g σ p i k := by
  induction n with
  | zero => simp [Suspect]
  | succ n ih =>
    rw [Suspect, ih]
    constructor
    · rintro ⟨⟨lose, prev⟩, now⟩
      refine ⟨lose, fun k hk => ?_⟩
      by_cases e : k = n
      · exact e.symm ▸ now
      · exact prev k (by omega)
    · rintro ⟨lose, all⟩
      exact ⟨⟨lose, fun k hk => all k (by omega)⟩, all n (by omega)⟩

theorem move_replace (i : I) (τ : Strategy S A) (n : Nat) :
    moveAt (replace σ i τ) p n =
      replace (moveAt σ p n) i (τ n (prefixAt p n)) := by
  funext j
  by_cases e : j = i <;> simp [moveAt, replace, e]

-- Extend on-path witnesses to a strategy legal on every history.
theorem persistent_iff (legal : ∀ i, Legal g i (σ i)) (start : p 0 = g.start) (i : I) :
    (∀ n, Suspect g v σ p i n) ↔
      ¬ v i ∧ ∃ τ, Legal g i τ ∧ Outcome g (replace σ i τ) p := by
  constructor
  · intro hs
    have hc : ∀ n, Compatible g σ p i n := fun n => (hs (n+1)).2
    let a := fun n => Classical.choose (hc n)
    have ha := fun n => Classical.choose_spec (hc n)
    classical
    let τ : Strategy S A := fun n h => if h = prefixAt p n then a n else σ i n h
    refine ⟨hs 0, τ, ?_, start, ?_⟩
    · intro n h
      by_cases e : h = prefixAt p n
      · subst h
        simp only [τ, if_true]
        exact (ha n).1
      · simp only [τ, if_neg e]
        exact legal i n h
    · intro n
      rw [move_replace]
      simp only [τ, if_true]
      exact (ha n).2
  · rintro ⟨lose, τ, valid, run⟩ n
    refine (suspect_prefix g v σ p i n).2 ⟨lose, ?_⟩
    intro k _
    have step := run.2 k
    rw [move_replace] at step
    exact ⟨τ k (prefixAt p k), valid k (prefixAt p k), step⟩

omit [DecidableEq I] in
theorem outcome_unique (q : Path S) (hp : Outcome g σ p) (hq : Outcome g σ q) :
    p = q := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact hp.1.trans hq.1.symm
    | succ k =>
      have hist : prefixAt p k = prefixAt q k := by
        funext j
        exact ih j.val j.isLt
      have moves : moveAt σ p k = moveAt σ q k := by
        unfold moveAt
        rw [hist]
      rw [← hp.2 k, ← hq.2 k, moves, ih k (Nat.lt_succ_self k)]

-- Observable paths with nonempty successor suspect sets.
def AdamPath : Prop :=
  p 0 = g.start ∧ ∀ n : Nat, ∃ i, Suspect g v σ p i (n+1)

def EveWins : Prop :=
  ∀ q, AdamPath g v σ q → ∀ i, (∀ n, Suspect g v σ q i n) → ¬ g.goal i q

theorem nash_iff_eve (run : Outcome g σ p) (legal : ∀ i, Legal g i (σ i))
    (pay : Matches g v p) : Nash g σ p ↔ EveWins g v σ := by
  constructor
  · intro ne q path i hs win
    obtain ⟨lose, τ, valid, dev⟩ := (persistent_iff g v σ q legal path.1 i).mp hs
    exact lose ((pay i).mp (ne.2.2 i τ valid q dev win))
  · intro safe
    refine ⟨run, legal, ?_⟩
    intro i τ valid q dev win
    by_cases h : v i
    · exact (pay i).mpr h
    · have hs := (persistent_iff g v σ q legal dev.1 i).mpr ⟨h, τ, valid, dev⟩
      exact False.elim (safe q ⟨dev.1, fun n => ⟨i, hs (n+1)⟩⟩ i hs win)

theorem synthesis_iff :
    (∃ σ p, Nash g σ p ∧ Matches g v p ∧ g.spec p) ↔
    (∃ σ p, Outcome g σ p ∧ (∀ i, Legal g i (σ i)) ∧
      Matches g v p ∧ g.spec p ∧ EveWins g v σ) := by
  constructor
  · rintro ⟨s, r, ne, pay, spec⟩
    exact ⟨s, r, ne.1, ne.2.1, pay, spec,
      (nash_iff_eve g v s r ne.1 ne.2.1 pay).mp ne⟩
  · rintro ⟨s, r, run, legal, pay, spec, safe⟩
    exact ⟨s, r, (nash_iff_eve g v s r run legal pay).mpr safe, pay, spec⟩

end CGES
