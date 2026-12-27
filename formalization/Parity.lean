import SuspectGame
namespace CGES.PG
open FH
variable {E D Q : Type} {m : Nat}

-- One pair of vertex priorities per round. The Eve priority can be
-- arbitrary at entry (Java stores the incoming deviation colour there).
def MinEven (c : Nat → Fin (m+1)) : Prop :=
  ∃ k : Nat, k % 2 = 0 ∧ (∀ N, ∃ n ≥ N, (c n).val = k) ∧
    ∃ N, ∀ n ≥ N, k ≤ (c n).val

def MaxOdd (u a : Nat → Nat) : Prop :=
  ∃ k : Nat, k % 2 = 1 ∧ (∀ N, ∃ n ≥ N, u n = k ∨ a n = k) ∧
    ∃ N, ∀ n ≥ N, u n ≤ k ∧ a n ≤ k

theorem flip (odd : m % 2 = 1) (c : Nat → Fin (m+1)) (u : Nat → Nat)
    (neutral : ∀ n, u (n+1) = 0) :
    MinEven c ↔ MaxOdd u (fun n => m - (c n).val) := by
  unfold MinEven MaxOdd
  dsimp only
  constructor
  · rintro ⟨k,even,recurs,N,bound⟩
    obtain ⟨j,_,hj⟩ := recurs 0
    have := (c j).isLt
    refine ⟨m-k,by omega,?_,N+1,?_⟩
    · intro t
      obtain ⟨n,hn,e⟩ := recurs t
      exact ⟨n,hn,.inr (by rw [e])⟩
    · rintro (_|n) hn
      · omega
      · have hb := bound (n+1) (by omega)
        rw [neutral]
        omega
  · rintro ⟨k,hk,recurs,N,bound⟩
    have hit (t : Nat) : ∃ n ≥ t, m - (c n).val = k := by
      obtain ⟨n,hn,e⟩ := recurs (t+1)
      cases n with
      | zero => omega
      | succ j => rw [neutral] at e; exact ⟨j+1,by omega,by omega⟩
    obtain ⟨j,_,hj⟩ := hit 0
    refine ⟨m-k,by omega,?_,N,?_⟩
    · intro t
      obtain ⟨n,hn,e⟩ := hit t
      exact ⟨n,hn,by omega⟩
    · intro n hn
      have := (bound n hn).2
      omega

structure Monitor (E Q : Type) (m : Nat) where
  init : Q
  step : Q → E → Q
  colour : Q → E → Fin (m+1)
  odd : m % 2 = 1

variable (M : Monitor E Q m) (R : E → D → Prop) (T : D → E → Prop)
abbrev Vertex (X Q : Type) (m : Nat) := X × Q × Fin (m+1)
def run (x : Path E) : Nat → Q
  | 0 => M.init
  | n+1 => M.step (run x n) (x n)
def colours (x : Path E) (n : Nat) := M.colour (run M x n) (x n)
def paint (q : Q) (e : E) : Fin (m+1) := ⟨m - (M.colour q e).val,by omega⟩

def first (u : Vertex E Q m) (a : Vertex D Q m) : Prop :=
  R u.1 a.1 ∧ a.2.1 = M.step u.2.1 u.1 ∧ a.2.2 = paint M u.2.1 u.1
def second (a : Vertex D Q m) (u : Vertex E Q m) : Prop :=
  T a.1 u.1 ∧ u.2.1 = a.2.1 ∧ u.2.2 = 0

def Base (x : Path E) (y : Path D) := ∀ n, R (x n) (y n) ∧ T (y n) (x (n+1))
def Product (u : Path (Vertex E Q m)) (a : Path (Vertex D Q m)) :=
  (u 0).2.1 = M.init ∧ ∀ n, first M R (u n) (a n) ∧ second T (a n) (u (n+1))

def up (x : Path E) (n : Nat) : Vertex E Q m := (x n,run M x n,0)
def mid (x : Path E) (y : Path D) (n : Nat) : Vertex D Q m :=
  (y n,run M x (n+1),paint M (run M x n) (x n))
def down {X : Type} (u : Path (Vertex X Q m)) : Path X := fun n => (u n).1

theorem lift_play (x : Path E) (y : Path D) (h : Base R T x y) :
    Product M R T (up M x) (mid M x y) :=
  ⟨rfl,fun n => ⟨⟨(h n).1,rfl,rfl⟩,⟨(h n).2,rfl,rfl⟩⟩⟩

variable (u : Path (Vertex E Q m)) (a : Path (Vertex D Q m))
theorem project (h : Product M R T u a) : Base R T (down u) (down a) :=
  fun n => ⟨(h.2 n).1.1,(h.2 n).2.1⟩

theorem sync (h : Product M R T u a) (n : Nat) :
    (u n).2.1 = run M (down u) n := by
  induction n with
  | zero => exact h.1
  | succ k ih => rw [(h.2 k).2.2.1,(h.2 k).1.2.1,ih]; rfl

def OddWin := MaxOdd (fun n => (u n).2.2.val) (fun n => (a n).2.2.val)

theorem parity (h : Product M R T u a) :
    OddWin u a ↔ MinEven (colours M (down u)) := by
  have eq : (fun n => (a n).2.2.val) = fun n => m - (colours M (down u) n).val := by
    funext n
    rw [(h.2 n).1.2.2,sync M R T u a h n]
    rfl
  unfold OddWin
  rw [eq]
  exact (flip M.odd _ _ (fun n => by rw [(h.2 n).2.2.2]; rfl)).symm

theorem finite_vertex {X : Type} (hx : Covered X) (hq : Covered Q) (k : Nat) :
    Covered (Vertex X Q k) :=
  pairCover hx (pairCover hq ⟨List.finRange (k+1),fun i => by
    apply List.mem_iff_getElem.mpr
    exact ⟨i.val,by simp,by simp⟩⟩)

theorem finite_edges (he : Covered E) (hd : Covered D) (hq : Covered Q) :
    (∃ es : List (Vertex E Q m × Vertex D Q m),
      ∀ e d, (e,d) ∈ es ↔ first M R e d) ∧
    (∃ es : List (Vertex D Q m × Vertex E Q m),
      ∀ d e, (d,e) ∈ es ↔ second T d e) := by
  have e := finite_vertex he hq m
  have d := finite_vertex hd hq m
  exact ⟨SG.enumerate e d _,SG.enumerate d e _⟩

-- Strategies may inspect the entire observed prefix, never the future.
def Causal {X Y : Type} (s : Path X → Path Y) :=
  ∀ x z n, (∀ k ≤ n, x k = z k) → s x n = s z n

theorem up_prefix (x z : Path E) (n : Nat) (h : ∀ k ≤ n, x k = z k) :
    up M x n = up M z n := by
  have eq : run M x n = run M z n := by
    induction n with
    | zero => rfl
    | succ k ih => rw [run,run,ih (fun j hj => h j (by omega)),h k (by omega)]
  simp [up,eq,h n (by omega)]

-- Both games select a D move. In the product the monitor fields are forced.
def BaseWin (e : E) :=
  ∃ s : Path E → Path D, Causal s ∧ (∀ x n, R (x n) (s x n)) ∧
    ∀ x, x 0 = e → Base R T x (s x) → MinEven (colours M x)

def ProdWin (e : E) :=
  ∃ s : Path (Vertex E Q m) → Path D, Causal s ∧
    (∀ z n, R (z n).1 (s z n)) ∧
    ∀ z w, (z 0).1 = e → Product M R T z w → down w = s z → OddWin z w

theorem strategies (e : E) : BaseWin M R T e ↔ ProdWin M R T e := by
  constructor
  · rintro ⟨s,c,l,h⟩
    refine ⟨fun z => s (down z),?_,fun z => l (down z),?_⟩
    · intro x z n eq
      exact c _ _ n (fun k hk => congrArg Prod.fst (eq k hk))
    · intro z w init play eq
      apply (parity M R T z w play).mpr
      have p := project M R T z w play
      change down w = s (down z) at eq
      rw [eq] at p
      exact h _ init p
  · rintro ⟨s,c,l,h⟩
    refine ⟨fun x => s (up M x),?_,fun x => l (up M x),?_⟩
    · intro x z n eq
      exact c _ _ n (fun k hk => up_prefix M x z k (fun j hj => eq j (by omega)))
    · intro x init play
      have p := lift_play M R T _ _ play
      exact (parity M R T _ _ p).mp (h _ _ init p rfl)

section Suspect
open SG
variable {P I S A : Type} [DecidableEq I] (b : Basis P)
    (g : Game I S A) (L : S → P → Bool) (φ : I → LTL P)
    (v : I → Prop) (σ : Profile I S A)

-- The automaton sees propositions and the suspect mask only.
abbrev Letter (P I : Type) := (P → Bool) × (I → Bool)
variable (B : Monitor (Letter P I) Q m)
def lab (e : Eve b I S) : Letter P I := (L e.1.1,e.2)
def monitor : Monitor (Eve b I S) Q m where
  init := B.init
  step q e := B.step q (lab b L e)
  colour q e := B.colour q (lab b L e)
  odd := B.odd

def Recognizes : Prop :=
  ∀ w : Path (Letter P I), MinEven (colours B w) ↔
    ∀ i, (∀ n, (w n).2 i = true) → ¬ LTL.Sat (fun n => (w n).1) 0 (φ i)

omit [DecidableEq I] in
theorem label_sync (x : Path (Eve b I S)) :
    colours (monitor b L B) x = colours B (lab b L ∘ x) := by
  funext n
  have eq : run (monitor b L B) x n = run B (lab b L ∘ x) n := by
    induction n with
    | zero => rfl
    | succ k ih => rw [run,run,ih]; rfl
  unfold colours
  rw [eq]
  rfl


variable (z : Path (Vertex (Eve b I S) Q m)) (w : Path (Vertex (Adam b I S A) Q m))
theorem objective (ok : Recognizes φ B)
    (h : Product (monitor b L B) (propose b g) (respond b g L) z w) :
    OddWin z w ↔ ∀ i, (∀ n, (down z n).2 i = true) →
      ¬ LTL.Sat (fun n => L (down z n).1.1) 0 (φ i) := by
  rw [parity _ _ _ _ _ h,label_sync,ok]
  rfl

theorem finite_game (hs : Covered S) (hi : Covered I) (ha : Covered A)
    (d : A) (hq : Covered Q) :
    Covered (Vertex (Eve b I S) Q m) ∧ Covered (Vertex (Adam b I S A) Q m) ∧
    (∃ es : List (Vertex (Eve b I S) Q m × Vertex (Adam b I S A) Q m),
      ∀ e r, (e,r) ∈ es ↔ first (monitor b L B) (propose b g) e r) ∧
    (∃ es : List (Vertex (Adam b I S A) Q m × Vertex (Eve b I S) Q m),
      ∀ r e, (r,e) ∈ es ↔ second (respond b g L) r e) := by
  obtain ⟨he,hd⟩ := SG.finite_vertices b hs hi ha d
  exact ⟨finite_vertex he hq m,finite_vertex hd hq m,finite_edges _ _ _ he hd hq⟩

def ProfileWin : Prop :=
  ∀ (u : Path (Vertex (Eve b I S) Q m)) (a : Path (Vertex (Adam b I S A) Q m)),
    (u 0).1 = start b g φ v →
    Product (monitor b L B) (propose b g) (respond b g L) u a →
    (∀ n, (a n).1.2 = moveAt σ (fun k => (u k).1.1.1) n) → OddWin u a

theorem transfer (ok : Recognizes φ B)
    (sem : ∀ i p, g.goal i p ↔ LTL.Sat (L ∘ p) 0 (φ i)) :
    SG.Wins b g L φ v σ ↔ ProfileWin b g L φ v σ B := by
  constructor
  · intro win u a init h moves
    let p : Path S := fun k => (u k).1.1.1
    have base := project _ _ _ _ _ h
    have play : SG.Play b g L φ v σ p (down u) := by
      refine ⟨init,fun n => ⟨rfl,?_⟩⟩
      have eq : down a n = (down u n,moveAt σ p n) :=
        Prod.ext (base n).1.1 (moves n)
      have hn := base n
      rw [eq] at hn
      exact hn
    apply (objective b g L φ B u a ok h).mpr
    intro i hs sat
    exact win p _ play i hs ((sem i p).mpr sat)
  · intro win p x h i hs goal
    let y : Path (Adam b I S A) := fun n => (x n,moveAt σ p n)
    have base : Base (propose b g) (respond b g L) x y := fun n => (h.2 n).2
    have prod := PG.lift_play (monitor b L B) _ _ _ _ base
    have eq : (fun k => (x k).1.1) = p := funext fun k => (h.2 k).1
    have won := win _ _ h.1 prod (fun n => congrArg (fun q => moveAt σ q n) eq.symm)
    have lose := (objective b g L φ B _ _ ok prod).mp won i hs
    change ¬ LTL.Sat (L ∘ (fun k => (x k).1.1)) 0 (φ i) at lose
    rw [eq] at lose
    exact lose ((sem i p).mp goal)

theorem nash_parity (ok : Recognizes φ B)
    (sem : ∀ i p, g.goal i p ↔ LTL.Sat (L ∘ p) 0 (φ i))
    (p : Path S) (runP : Outcome g σ p) (legal : ∀ i, Legal g i (σ i))
    (pay : Matches g v p) :
    Nash g σ p ↔ ProfileWin b g L φ v σ B :=
  (SG.nash_iff b g L φ v σ p runP legal pay).trans (transfer b g L φ v σ B ok sem)

end Suspect
end CGES.PG

namespace CGES.PG
variable {E : Type} {Q : Type} {m : Nat}
theorem tail_min (c : Nat → Fin (m+1)) (k : Nat) :
    MinEven (fun n => c (k+n)) ↔ MinEven c := by
  unfold MinEven
  dsimp only
  constructor
  · rintro ⟨i,hi,hit,N,h⟩
    refine ⟨i,hi,?_,k+N,?_⟩
    · intro t
      obtain ⟨j,hj,e⟩ := hit t
      exact ⟨k+j,by omega,e⟩
    · intro j hj
      have e := h (j-k) (by omega)
      rwa [show k+(j-k) = j by omega] at e
  · rintro ⟨i,hi,hit,N,h⟩
    refine ⟨i,hi,?_,N,fun j hj => h (k+j) (by omega)⟩
    intro t
    obtain ⟨j,hj,e⟩ := hit (k+t)
    exact ⟨j-k,by omega,by rwa [show k+(j-k) = j by omega]⟩

theorem resume (M : Monitor E Q m) (x : Path E) (k : Nat) :
    MinEven (colours { M with init := run M x k } (fun n => x (k+n))) ↔
    MinEven (colours M x) := by
  let B := { M with init := run M x k }
  have eq : colours B (fun n => x (k+n)) = fun n => colours M x (k+n) := by
    funext n
    have r : run B (fun j => x (k+j)) n = run M x (k+n) := by
      induction n with
      | zero => rfl
      | succ j ih => rw [run,ih,Nat.add_succ,run]
    unfold colours
    rw [r]
  rw [show colours { M with init := run M x k } (fun n => x (k+n)) = _ from eq]
  exact tail_min _ _
end CGES.PG
