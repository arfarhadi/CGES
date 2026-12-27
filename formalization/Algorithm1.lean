import Reachable

namespace CGES.Algorithm1
open FH SafeTS Numbering Lasso
noncomputable section
open Classical

-- The bound is sufficient to stop naturally, even on a negative instance.
def Stops {X : Type} [DecidableEq X] (E : X → List (X × Bool)) (n : Nat) :=
  ∀ x, let r := explore E n x
       (frontier E r).find? (fun i => fresh r i.1) = none ∧ r.length ≤ n+1

theorem stops {X : Type} [DecidableEq X] (E : X → List (X × Bool))
    (xs : List X) (all : ∀ x, x ∈ xs) : Stops E xs.length := by
  intro x
  constructor
  · apply List.find?_eq_none.mpr
    rintro i hi freshI
    obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp hi
    obtain ⟨⟨y,c⟩,he,rfl⟩ := List.mem_map.mp h
    exact (fresh_iff _ y).mp freshI
      ((explored E xs all x).2.2 j.1 y c ⟨j.2,hj⟩ he)
  · suffices ∀ n (s : List (Item X)), (grow E s n).length ≤ n+s.length from
      this xs.length [(x,[])]
    intro n
    induction n with
    | zero => simp [grow]
    | succ n ih =>
      intro s
      rw [grow]
      split
      · omega
      · next i _ => have h := ih (i::s); simp only [List.length_cons] at h; omega

variable {P I S A K Q : Type} [DecidableEq I] {m : Nat}
  (b : Basis P) (g : Game I S A) (L : S → P → Bool)
  (φ : I → LTL P) (v : I → Prop) (D : PG.Monitor (PG.Letter P I) K m)
  (hs : Covered S) (hi : Covered I) (ha : Covered A) (a₀ : A)
  (hk : Covered K) (hq : Covered Q)

def enum {X : Type} (h : Covered X) := Classical.choose h
theorem covers {X : Type} (h : Covered X) : ∀ x, x ∈ enum h := Classical.choose_spec h

def history (b : Basis P) (hs : Covered S) (hi : Covered I) : Covered (Node b I S) :=
  pairCover hs (funCover hi (tableCover b) (fun _ => false))

def nominalGraph (hc : Covered (Node b I S × K)) : Spec (Node b I S × K) where
  all := enum hc
  cover := covers hc
  seed x := x = (initial b g φ,D.init)
  edge x y := ∃ a, LegalMove b g x.1 a ∧
    y = (advance b g L x.1 a,(PG.monitor b L D).step x.2 (nominal b v x.1))
  owner _ := true
  priority _ := 0

omit [DecidableEq I] in
theorem before_exact (hc : Covered (Node b I S × K)) (h : Node b I S) (q : K) :
    (h,q) ∈ vertices (nominalGraph b g L φ v D hc) ↔ Before b g L φ v D h q := by
  rw [exact_vertices]
  constructor
  · suffices ∀ x, Reach (nominalGraph b g L φ v D hc) x → Before b g L φ v D x.1 x.2
      from this (h,q)
    intro x r
    induction r with
    | start e => change _ = (initial b g φ,D.init) at e; rw [e]; exact .init
    | next _ e ih => obtain ⟨a,leg,rfl⟩ := e; exact .next ih leg
  · intro r
    induction r with
    | init => exact .start rfl
    | next _ leg ih => exact .next ih ⟨_,leg,rfl⟩

omit [DecidableEq I] in
theorem finitePG (b : Basis P) (hs : Covered S) (hi : Covered I) (ha : Covered A)
    (a₀ : A) (hk : Covered K) (m : Nat) : Covered (PV b I S A K m) := by
  obtain ⟨e,d⟩ := SG.finite_vertices b hs hi ha a₀
  exact Pos.finite_sum (PG.finite_vertex e hk m) (PG.finite_vertex d hk m)

def arenaSpec :=
  (product b g L φ v D (enum (finitePG b hs hi ha a₀ hk m)) (covers (finitePG b hs hi ha a₀ hk m)))

local notation "pre" => nominalGraph b g L φ v D (pairCover (history b hs hi) hk)
local notation "rcov" => pairCover hq (history b hs hi)
local notation "mcov" => funCover hi ha a₀
variable (win : Idx (arenaSpec b g L φ v D hs hi ha a₀ hk) → Bool)
  (pick : Idx (arenaSpec b g L φ v D hs hi ha a₀ hk) → Idx (arenaSpec b g L φ v D hs hi ha a₀ hk))
  (B : RG.NBA Q P)
local notation "cert" => rows (arenaSpec b g L φ v D hs hi ha a₀ hk) win pick
local notation "sts" => RG.certified cert b g L φ (buildOut b g L (enum mcov)) (buildIndex cert b g L φ v D (decode (arenaSpec b g L φ v D hs hi ha a₀ hk)) (enum hk))

def run := Lasso.search sts B RG.free (enum rcov)

set_option maxHeartbeats 1500000 in
theorem total_correctness
    (ok : Verify.check cert = true)
    (fallback : S → I → A) (legal : ∀ s i, g.allowed i s (fallback s i))
    (recog : PG.Recognizes φ D) (basisOK : ∀ i, φ i ∈ b.xs)
    (goals : ∀ i q, g.goal i q ↔ LTL.Sat (L ∘ q) 0 (φ i))
    (Φ : LTL P) (nba : RG.Recognizes B φ v Φ)
    (spec : ∀ q, g.spec q ↔ LTL.Sat (L ∘ q) 0 Φ) :
    let result := run b g L φ v D hs hi ha a₀ hk hq win pick B
    Stops (adj pre) (enum (pairCover (history b hs hi) hk)).length ∧
    (∀ h q, (h,q) ∈ vertices pre ↔ Before b g L φ v D h q) ∧
    Stops (adj (arenaSpec b g L φ v D hs hi ha a₀ hk)) (enum (finitePG b hs hi ha a₀ hk m)).length ∧
    Stops (RG.transitions sts B RG.free) (enum rcov).length ∧
    ((∃ w, result = some w) ↔ ∃ σ r, Nash g σ r ∧ Matches g v r ∧ g.spec r) ∧
    (result = none ↔ ¬ ∃ σ r, Nash g σ r ∧ Matches g v r ∧ g.spec r) ∧
    (∀ w, result = some w →
      ∃ (U : Type) (_ : Covered U) (ctrl : FM.Machine U I S A),
        let q := fun n => (FM.pathOf b w n).1
        Nash g ctrl.profile q ∧ Matches g v q ∧ g.spec q ∧
          ∀ r, Outcome g ctrl.profile r → r = q) := by
  let result := run b g L φ v D hs hi ha a₀ hk hq win pick B
  have idx := built_exact cert b g L φ v D (decode (arenaSpec b g L φ v D hs hi ha a₀ hk)) (enum mcov) (enum hk)
    (covers mcov) (covers hk)
  have faith := faithful b g L φ v D (enum (finitePG b hs hi ha a₀ hk m)) (covers (finitePG b hs hi ha a₀ hk m)) win pick
  have full := eve b g L φ v D (enum (finitePG b hs hi ha a₀ hk m)) (covers (finitePG b hs hi ha a₀ hk m)) win pick
  have routes := routing b g L φ v D (enum (finitePG b hs hi ha a₀ hk m)) (covers (finitePG b hs hi ha a₀ hk m)) win pick
  have complete := Numbering.entries b g L φ v D (enum (finitePG b hs hi ha a₀ hk m)) (covers (finitePG b hs hi ha a₀ hk m))
  have iffNE := (Completeness.synthesis_iff b g L φ v D cert ok (decode (arenaSpec b g L φ v D hs hi ha a₀ hk))
    full faith recog basisOK goals _ _ idx B Φ nba spec (enum rcov) (covers rcov)
    fallback legal routes complete hk).symm
  refine ⟨stops _ _ (covers _),before_exact b g L φ v D _,stops _ _ (covers (finitePG b hs hi ha a₀ hk m)),
    stops _ _ (covers rcov),iffNE,?_,?_⟩
  · rw [← iffNE]
    change result = none ↔ ¬ ∃ w, result = some w
    cases result <;> simp
  · exact FM.search_nash b g L v D cert (decode (arenaSpec b g L φ v D hs hi ha a₀ hk)) fallback legal ok faith routes
      φ _ _ idx complete recog hk B Φ nba goals spec (enum rcov) (covers rcov)
end
end CGES.Algorithm1
