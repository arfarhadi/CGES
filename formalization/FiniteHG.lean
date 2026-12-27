import History

namespace CGES.FH
open LTL
-- A finite cover need not be duplicate-free.
def Covered (X : Type) := ∃ xs : List X, ∀ x, x ∈ xs

theorem boolCover : Covered Bool := by
  refine ⟨[true,false], ?_⟩
  intro b
  cases b <;> simp

theorem pairCover {X Y : Type} (hx : Covered X) (hy : Covered Y) :
    Covered (X × Y) := by
  obtain ⟨xs,h⟩ := hx
  obtain ⟨ys,k⟩ := hy
  refine ⟨xs.flatMap (fun x => ys.map (Prod.mk x)), ?_⟩
  rintro ⟨x,y⟩
  exact List.mem_flatMap.mpr ⟨x,h x,List.mem_map.mpr ⟨y,k y,rfl⟩⟩

theorem funCover {X Y : Type} (hx : Covered X) (hy : Covered Y) (d : Y) :
    Covered (X → Y) := by
  classical
  obtain ⟨xs,h⟩ := hx
  obtain ⟨ys,k⟩ := hy
  have partialCover (l : List X) : ∃ fs : List (X → Y), ∀ f : X → Y,
      ∃ g ∈ fs, ∀ x ∈ l, g x = f x := by
    induction l with
    | nil => exact ⟨[fun _ => d], fun _ => ⟨_, List.mem_singleton_self _, by simp⟩⟩
    | cons x l ih =>
      obtain ⟨fs,H⟩ := ih
      refine ⟨fs.flatMap (fun g => ys.map (fun y z => if z = x then y else g z)), ?_⟩
      intro f
      obtain ⟨g,hg,e⟩ := H f
      refine ⟨_,List.mem_flatMap.mpr ⟨g,hg,List.mem_map.mpr ⟨f x,k _,rfl⟩⟩,?_⟩
      intro z hz
      by_cases a : z = x
      · simp [a]
      · simp [a,e z ((List.mem_cons.mp hz).resolve_left a)]
  obtain ⟨fs,H⟩ := partialCover xs
  refine ⟨fs, fun f => ?_⟩
  obtain ⟨g,hg,e⟩ := H f
  have eq : g = f := funext fun x => e x (h x)
  exact eq ▸ hg

variable {P I S A : Type}
def subs : LTL P → List (LTL P)
  | .neg f => .neg f :: subs f
  | .next f => .next f :: subs f
  | .both f g => .both f g :: (subs f ++ subs g)
  | .either f g => .either f g :: (subs f ++ subs g)
  | .untilF f g => .untilF f g :: (subs f ++ subs g)
  | f => [f]

theorem self_sub (f : LTL P) : f ∈ subs f := by cases f <;> simp [subs]

theorem closed (f t : LTL P) (h : t ∈ subs f) : subs t ⊆ subs f := by
  induction f <;> simp only [subs,List.mem_cons,List.mem_append,List.not_mem_nil] at h ⊢
  all_goals
    intro z hz
    rcases h with rfl | h
    · exact hz
    · simp only [List.mem_cons,List.mem_append] at *
      all_goals
        right
        first
        | rename_i ih; exact ih h hz
        | rename_i ih jh; cases h with
          | inl a => exact Or.inl (ih a hz)
          | inr a => exact Or.inr (jh a hz)

-- One common basis across agents avoids dependent tables.
structure Basis (P : Type) where
  xs : List (LTL P)
  down : ∀ t ∈ xs, subs t ⊆ xs

def basis (agents : List I) (φ : I → LTL P) : Basis P where
  xs := agents.flatMap (fun i => subs (φ i))
  down := by
    intro t ht z hz
    obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp ht
    exact List.mem_flatMap.mpr ⟨i,hi,closed _ _ h hz⟩

abbrev Bit (b : Basis P) := {t // t ∈ b.xs}
abbrev Val (b : Basis P) := Bit b → Bool
abbrev Table (b : Basis P) := Val b → Bool

theorem tableCover (b : Basis P) : Covered (Table b) := by
  have bits : Covered (Bit b) := ⟨b.xs.attach, fun x => List.mem_attach _ _⟩
  exact funCover (funCover bits boolCover false) boolCover false

-- Evaluate a subformula now, given the subformula values one step later.
def back (l : P → Bool) (v : LTL P → Bool) : LTL P → Bool
  | .lit c => c
  | .atom p => l p
  | .neg f => !(back l v f)
  | .both f g => back l v f && back l v g
  | .either f g => back l v f || back l v g
  | .next f => v f
  | .untilF f g => back l v g || (back l v f && v (.untilF f g))

theorem back_ok (w : Word P) (n : Nat) (v : LTL P → Bool) (t : LTL P)
    (h : ∀ z ∈ subs t, v z = true ↔ Sat w (n+1) z) :
    back (w n) v t = true ↔ Sat w n t := by
  induction t with
  | lit | atom => simp [Sat, back]
  | next f => exact h f (by simp [subs,self_sub])
  | neg f ih =>
    have e := ih (fun z hz => h z (by simp [subs,hz]))
    rw [back, Sat, ← e]
    cases back (w n) v f <;> simp
  | both f g ih jh | either f g ih jh | untilF f g ih jh =>
    have e := ih (fun z hz => h z (by simp [subs,hz]))
    have d := jh (fun z hz => h z (by simp [subs,hz]))
    first
    | rw [until_split,back,Bool.or_eq_true,Bool.and_eq_true,e,d,h _ (self_sub _)]
    | simp only [back,Sat,Bool.and_eq_true,Bool.or_eq_true,e,d]

variable (b : Basis P)
noncomputable def readBit (v : Val b) (t : LTL P) : Bool := by
  classical
  exact if h : t ∈ b.xs then v ⟨t,h⟩ else false

noncomputable def update (l : P → Bool) (r : Table b) : Table b :=
  fun v => r (fun t => back l (readBit b v) t.val)

noncomputable def truth (w : Word P) (n : Nat) : Val b := by
  classical
  exact fun t => decide (Sat w n t.val)

theorem read_ok (w : Word P) (n : Nat) (t : LTL P) (ht : t ∈ b.xs) :
    readBit b (truth b w n) t = true ↔ Sat w n t := by
  simp [readBit, ht, truth]

theorem update_ok (w : Word P) (n : Nat) (r : Table b) :
    update b (w n) r (truth b w (n+1)) = r (truth b w n) := by
  unfold update
  apply congrArg r
  funext t
  have e := back_ok w n (readBit b (truth b w (n+1))) t.val
    (fun z hz => read_ok b w _ z (b.down _ t.property hz))
  apply Bool.eq_iff_iff.mpr
  simpa [truth] using e

noncomputable def code (w : Word P) (f : LTL P) : Nat → Table b
  | 0 => fun v => readBit b v f
  | n+1 => update b (w n) (code w f n)

theorem code_ok (w : Word P) (f : LTL P) (hf : f ∈ b.xs) (n : Nat) :
    code b w f n (truth b w n) = true ↔ Sat w 0 f := by
  induction n with
  | zero => exact read_ok b w 0 f hf
  | succ k ih => rw [code, update_ok, ih]

theorem continuation (u w : Word P) (f : LTL P) (hf : f ∈ b.xs) (n : Nat)
    (same : ∀ k, k < n → u k = w k) :
    code b u f n (truth b w n) = true ↔ Sat w n (residual u f n) := by
  have eq : code b u f n = code b w f n := by
    induction n with
    | zero => rfl
    | succ k ih => rw [code, code, same k (by omega), ih (fun j hj => same j (by omega))]
  rw [eq, HG.prefix_residual u w f n same, residual_sat, code_ok b w f hf]

abbrev Node (I S : Type) := S × (I → Table b)
variable (g : Game I S A) (L : S → P → Bool) (φ : I → LTL P)

noncomputable def initial : Node b I S :=
  (g.start, fun i v => readBit b v (φ i))
noncomputable def advance (x : Node b I S) (a : I → A) : Node b I S :=
  (g.step x.1 a, fun i => update b (L x.1) (x.2 i))
noncomputable def decorate (p : Path S) (n : Nat) : Node b I S :=
  (p n, fun i => code b (L ∘ p) (φ i) n)

theorem lift_run (a : Nat → I → A) (p : Path S) (h : HG.Run g a p) :
    decorate b L φ p 0 = initial b g φ ∧
    ∀ n, advance b g L (decorate b L φ p n) (a n) = decorate b L φ p (n+1) := by
  constructor
  · simp [decorate,code,initial,h.1]
  · intro n
    simp [decorate,code,advance,(h.2 n).2]

theorem finite_history (hs : Covered S) (hi : Covered I) :
    ∃ B : Basis P, Covered (Node B I S) ∧
      ∀ (p q : Path S) (n : Nat) (i : I),
        (∀ k, k < n → L (p k) = L (q k)) →
        ((decorate B L φ p n).2 i (truth B (L ∘ q) n) = true ↔
          Sat (L ∘ q) n ((HG.decorate L φ p n).goals i)) := by
  obtain ⟨agents,all⟩ := hi
  let B := basis agents φ
  refine ⟨B, pairCover hs (funCover ⟨agents,all⟩ (tableCover B) (fun _ => false)), ?_⟩
  intro p q n i same
  have mem : φ i ∈ B.xs := List.mem_flatMap.mpr ⟨i,all i,self_sub _⟩
  exact continuation B (L ∘ p) (L ∘ q) (φ i) mem n same

theorem unique_run (p : Path S) (a : Nat → I → A) (h : HG.Run g a p)
    (x : Path (Node b I S)) (start : x 0 = initial b g φ)
    (step : ∀ n, advance b g L (x n) (a n) = x (n+1)) :
    x = decorate b L φ p := by
  have H := lift_run b g L φ a p h
  funext n
  induction n with
  | zero => exact start.trans H.1.symm
  | succ k ih => rw [← step, ← H.2 k, ih]

-- Enumerate exactly the legal labelled transitions, including unreachable sources.
theorem finite_edges (hs : Covered S) (hi : Covered I) (ha : Covered A) (d : A) :
    ∃ edges : List (Node b I S × (I → A) × Node b I S),
      ∀ x a y, (x,a,y) ∈ edges ↔
        (∀ i, g.allowed i x.1 (a i)) ∧ advance b g L x a = y := by
  classical
  have nodes : Covered (Node b I S) :=
    pairCover hs (funCover hi (tableCover b) (fun _ => false))
  obtain ⟨es,all⟩ := pairCover nodes (pairCover (funCover hi ha d) nodes)
  refine ⟨es.filter (fun e => decide ((∀ i, g.allowed i e.1.1 (e.2.1 i)) ∧
    advance b g L e.1 e.2.1 = e.2.2)), ?_⟩
  intro x a y
  simp [all]

end CGES.FH
