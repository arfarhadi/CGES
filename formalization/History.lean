import Synthesis

namespace CGES
inductive LTL (P : Type) where
  | lit (b : Bool)
  | atom (p : P)
  | neg (f : LTL P)
  | both (f g : LTL P)
  | either (f g : LTL P)
  | next (f : LTL P)
  | untilF (f g : LTL P)

namespace LTL
variable {P : Type}
def eventually (f : LTL P) := untilF (.lit true) f
def always (f : LTL P) := neg (eventually (.neg f))
def release (f g : LTL P) := neg (untilF (.neg f) (.neg g))
def weakUntil (f g : LTL P) := either (untilF f g) (always f)

abbrev Word (P : Type) := Nat → P → Bool

def Sat (w : Word P) (n : Nat) : LTL P → Prop
  | .lit b => b = true
  | .atom a => w n a = true
  | .neg f => ¬ Sat w n f
  | .both f g => Sat w n f ∧ Sat w n g
  | .either f g => Sat w n f ∨ Sat w n g
  | .next f => Sat w (n+1) f
  | .untilF f g => ∃ k, n ≤ k ∧ Sat w k g ∧ ∀ j, n ≤ j → j < k → Sat w j f

-- Expand until outside X. The original obligation survives under X.
def expand : LTL P → LTL P
  | .neg f => .neg f.expand
  | .both f g => .both f.expand g.expand
  | .either f g => .either f.expand g.expand
  | .untilF f g => .either g.expand (.both f.expand (.next (.untilF f g)))
  | f => f

-- Only applied to expanded formulas, where every U is guarded by X.
def tick (l : P → Bool) : LTL P → LTL P
  | .atom a => .lit (l a)
  | .neg f => .neg (tick l f)
  | .both f g => .both (tick l f) (tick l g)
  | .either f g => .either (tick l f) (tick l g)
  | .next f => f
  | f => f

variable (w : Word P) (n : Nat) (f g : LTL P)
theorem until_split :
    Sat w n (untilF f g) ↔ Sat w n g ∨ (Sat w n f ∧ Sat w (n+1) (untilF f g)) := by
  simp only [Sat]
  constructor
  · rintro ⟨k, hk, endG, pre⟩
    by_cases e : n = k
    · exact .inl (e.symm ▸ endG)
    · exact .inr ⟨pre n (by omega) (by omega), k, by omega, endG,
        fun j hj => pre j (by omega)⟩
  · rintro (now | ⟨first, k, hk, endG, pre⟩)
    · exact ⟨n, Nat.le_refl n, now, fun j hj lt => by omega⟩
    · refine ⟨k, by omega, endG, fun j hj lt => ?_⟩
      by_cases e : j = n
      · exact e.symm ▸ first
      · exact pre j (by omega) lt

theorem expand_sat : Sat w n f.expand ↔ Sat w n f := by
  induction f with
  | untilF a b ha hb =>
    rw [until_split w n a b, expand, Sat, Sat, Sat, ha, hb]
  | _ => simp_all only [expand, Sat]

theorem tick_expand : Sat w (n+1) (tick (w n) f.expand) ↔ Sat w n f := by
  induction f with
  | untilF a b ha hb =>
    rw [until_split w n a b, expand, tick, tick, tick, Sat, Sat, ha, hb]
  | _ => simp_all only [expand, tick, Sat]

def residual (w : Word P) (f : LTL P) : Nat → LTL P
  | 0 => f.expand
  | k+1 => (tick (w k) (residual w f k)).expand

theorem residual_sat : Sat w n (residual w f n) ↔ Sat w 0 f := by
  induction n with
  | zero => exact expand_sat w 0 f
  | succ k ih =>
    rw [residual, expand_sat, ← ih]
    cases k with
    | zero => exact (tick_expand w 0 f).trans (expand_sat w 0 f).symm
    | succ j =>
      let a := tick (w j) (residual w f j)
      exact (tick_expand w (j+1) a).trans (expand_sat w (j+1) a).symm

end LTL

open LTL
namespace HG
variable {I S A P : Type}

structure Node (I S P : Type) where
  state : S
  goals : I → LTL P

variable (g : Game I S A) (L : S → P → Bool) (φ : I → LTL P)

def initial : Node I S P := ⟨g.start, fun i => (φ i).expand⟩
def advance (x : Node I S P) (a : I → A) : Node I S P :=
  ⟨g.step x.state a, fun i => (tick (L x.state) (x.goals i)).expand⟩

def decorate (p : Path S) (n : Nat) : Node I S P :=
  ⟨p n, fun i => residual (L ∘ p) (φ i) n⟩

def project (x : Path (Node I S P)) : Path S := fun n => (x n).state

variable (a : Nat → I → A) (p : Path S) (x : Path (Node I S P))
def Run : Prop :=
  p 0 = g.start ∧ ∀ n, (∀ i, g.allowed i (p n) (a n i)) ∧
    g.step (p n) (a n) = p (n+1)

def HistoryRun : Prop :=
  x 0 = initial g φ ∧ ∀ n, (∀ i, g.allowed i (x n).state (a n i)) ∧
    advance g L (x n) (a n) = x (n+1)

theorem lift_run (h : Run g a p) : HistoryRun g L φ a (decorate L φ p) := by
  constructor
  · simp [decorate, initial, residual, h.1]
  · intro n
    refine ⟨(h.2 n).1, ?_⟩
    simp [advance, decorate, residual, (h.2 n).2]

theorem project_run (h : HistoryRun g L φ a x) : Run g a (project x) := by
  exact ⟨congrArg Node.state h.1, fun n =>
    ⟨(h.2 n).1, congrArg Node.state (h.2 n).2⟩⟩

theorem canonical (h : HistoryRun g L φ a x) : x = decorate L φ (project x) := by
  have other := lift_run g L φ a _ (project_run g L φ a x h)
  funext n
  induction n with
  | zero => exact h.1.trans other.1.symm
  | succ k ih => rw [← (h.2 k).2, ← (other.2 k).2, ih]

theorem run_iff : Run g a p ↔ ∃ x, HistoryRun g L φ a x ∧ project x = p := by
  constructor
  · exact fun h => ⟨_, lift_run g L φ a p h, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact project_run g L φ a y hy

-- Any continuation sharing the consumed prefix can be used, even after deviation.
theorem prefix_residual (u w : Word P) (f : LTL P) (n : Nat)
    (same : ∀ k, k < n → u k = w k) : residual u f n = residual w f n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [residual, residual, same k (by omega), ih (fun j hj => same j (by omega))]

theorem history_correct (h : HistoryRun g L φ a x) (i : I) (n : Nat)
    (q : Path S) (same : ∀ k, k < n → L (project x k) = L (q k)) :
    Sat (L ∘ q) n ((x n).goals i) ↔ Sat (L ∘ q) 0 (φ i) := by
  have eq := congrArg (fun y : Path (Node I S P) => (y n).goals i)
    (canonical g L φ a x h)
  change (x n).goals i = residual (L ∘ project x) (φ i) n at eq
  rw [eq, prefix_residual (L ∘ project x) (L ∘ q) _ n same, residual_sat]

theorem payoff_preserved (h : HistoryRun g L φ a x) (v : I → Prop) (n : Nat) :
    (∀ i, Sat (L ∘ project x) n ((x n).goals i) ↔ v i) ↔
    (∀ i, Sat (L ∘ project x) 0 (φ i) ↔ v i) := by
  simp only [history_correct g L φ a x h _ n (project x) (fun _ _ => rfl)]

end HG
end CGES

namespace CGES.HG
open LTL
variable {I S A P : Type}

-- Connect the history invariant to the payoff predicate in Synthesis.
theorem matches_iff (g : Game I S A) (L : S → P → Bool) (φ : I → LTL P)
    (sem : ∀ i p, g.goal i p ↔ Sat (L ∘ p) 0 (φ i))
    (a : Nat → I → A) (x : Path (Node I S P)) (h : HistoryRun g L φ a x)
    (v : I → Prop) (n : Nat) :
    Matches g v (project x) ↔ ∀ i, Sat (L ∘ project x) n ((x n).goals i) ↔ v i := by
  rw [payoff_preserved g L φ a x h v n]
  simp only [Matches, sem]

end CGES.HG
