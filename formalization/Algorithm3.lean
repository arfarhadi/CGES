import Choices

namespace CGES.Algorithm3
open FH SafeTS Lasso
variable {R V M W : Type}
abbrev Request (R V M : Type) := Sum R V × M
abbrev Rules (R V M : Type) := List (Request R V M)
inductive Mode where | independent | cumulative
  deriving DecidableEq, Repr

def trial (mode : Mode) (old : Rules R V M) (q : Request R V M) :=
  match mode with
  | .independent => [q]
  | .cumulative => q :: old

def commit (mode : Mode) (old : Rules R V M) (q : Request R V M) (ans : Option W) :=
  match mode, ans with
  | .cumulative, some _ => q :: old
  | _, _ => old

def session (solve : Rules R V M → Option W) (mode : Mode) (old : Rules R V M) :
    List (Request R V M) → Rules R V M
  | [] => old
  | q::qs => session solve mode (commit mode old q (solve (trial mode old q))) qs

theorem independent (solve : Rules R V M → Option W) (old qs) :
    session solve .independent old qs = old := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simpa [session,commit] using ih

theorem retained (solve : Rules R V M → Option W) (old qs) :
    old ⊆ session solve .cumulative old qs ∧
    (session solve .cumulative old qs).length ≤ old.length + qs.length := by
  induction qs generalizing old with
  | nil => simp [session]
  | cons q qs ih =>
    rw [session]
    cases solve (trial .cumulative old q) with
    | none =>
      simpa only [commit,List.length_cons] using
        And.intro (ih old).1 (Nat.le.step (ih old).2)
    | some w =>
      have h := ih (q::old)
      refine ⟨fun _ e => h.1 (List.mem_cons_of_mem q e),?_⟩
      simp only [commit,List.length_cons] at *
      omega

def permits [DecidableEq R] [DecidableEq V] [DecidableEq M]
    (cs : Rules R V M) (s : Sum R V) (a : M) :=
  cs.all fun p => decide (p.1 = s → p.2 = a)

theorem permits_iff [DecidableEq R] [DecidableEq V] [DecidableEq M]
    (cs : Rules R V M) (s : Sum R V) (a : M) :
    permits cs s a = true ↔ ∀ b, (s,b) ∈ cs → b = a := by
  simp only [permits,List.all_eq_true,decide_eq_true_eq]
  constructor
  · exact fun h b hb => h (s,b) hb rfl
  · rintro h ⟨t,c⟩ ht eq; change t = s at eq; subst t; exact h c ht

section PG
variable {P I S A K : Type} {m : Nat} (b : Basis P)
  (d : Verify.Input V) (decode : V → PV b I S A K m)
  [DecidableEq R] [DecidableEq V] [DecidableEq (I → A)]
  (cs : Rules R V (I → A)) (win : V → Bool) (pick : V → V)

def allowed (z t : V) :=
  match decode z,decode t with
  | .inl _,.inr r => permits cs (.inr z) r.1.2
  | _,_ => true

-- Winner and pick are the fresh solver answer on the filtered arena.
def restrict : Verify.Input V :=
  { d with succ := fun z => (d.succ z).filter (allowed b decode cs z)
           winner := win
           pick := pick }

local notation "D" => restrict b d decode cs win pick

theorem picked (ok : Verify.check D = true) (z e r)
    (hz : decode z = .inl e) (hr : decode (pick z) = .inr r) :
    ∀ a, (.inr z,a) ∈ cs → a = r.1.2 := by
  have h : allowed b decode cs z (pick z) = true :=
    (List.mem_filter.mp (Verify.unpack D ok z).1).2
  simp only [allowed,hz,hr] at h
  exact (permits_iff _ _ _).mp h

variable [DecidableEq I] (g : Game I S A) (L : S → P → Bool)
  (B : PG.Monitor (PG.Letter P I) K m)

theorem faithful (h : Faithful d b g L B decode) : Faithful D b g L B decode := by
  exact ⟨h.evePr,h.adamPr,fun z t e eq mem => h.left z t e eq (List.mem_filter.mp mem).1,
    fun z t r eq mem => h.right z t r eq (List.mem_filter.mp mem).1⟩

theorem routing (h : FM.Routing b g L d decode) : FM.Routing b g L D decode := by
  refine ⟨h.adam,?_⟩
  intro z a y hz resp
  obtain ⟨t,ht,rest⟩ := h.reply z a y hz resp
  exact ⟨t,List.mem_filter.mpr ⟨ht,by simp [allowed,hz]⟩,rest⟩
end PG

section Search
variable {P I S A K Q : Type} {m : Nat} [DecidableEq I] [DecidableEq V]
  (b : Basis P) (g : Game I S A) (L : S → P → Bool)
  (φ : I → LTL P) (v : I → Prop)
  (D : PG.Monitor (PG.Letter P I) K m) (decode : V → PV b I S A K m)
  (out : Node b I S → List ((I → A) × Node b I S))
  (entries : Node b I S → (I → A) → List (K × V))
  (B : RG.NBA Q P)
  [DecidableEq Q] [DecidableEq (Node b I S)] [DecidableEq (I → A)]
  (vs : List (RG.State Q (Node b I S))) (all : ∀ z, z ∈ vs)
  (cs : Rules (RG.State Q (Node b I S)) V (I → A))
  (d : Verify.Input V) (ok : Verify.check d = true)
  (index : Exact b g L φ v D decode out entries)

local notation "T" => RG.certified d b g L φ out entries
local notation "guardRG" => (fun z a => permits cs (Sum.inl z) a)

noncomputable def solve := search T B guardRG vs

-- Semantic search space: a legal play with all deviation entries
-- protectable in the restricted parity game, plus an accepting NBA run.
def Feasible :=
  ∃ (p : Path S) (a : Path (I → A)) (q : Path Q) (c : Path Bool),
    RG.Protected d b g L φ v ok D decode p a ∧
    RG.BuchiRun B (L ∘ p) q c ∧ RG.Inf c ∧
    ∀ n y, (.inl (q n,decorate b L φ p n),y) ∈ cs → y = a n

include index all in
theorem complete :
    (∃ w, solve b g L φ out entries B vs cs d = some w) ↔
      Feasible b g L φ v D decode B cs d ok := by
  unfold solve
  rw [search_iff _ _ _ _ all]
  constructor
  · rintro ⟨x,u,c,walk,inf,rfl⟩
    obtain ⟨⟨a,sa,guard⟩,buchi⟩ := RG.project T B guardRG u c walk
    obtain ⟨p,eq,prot⟩ := (RG.safe_iff d b g L φ v out entries ok D decode index _ _).mp sa
    rw [eq] at buchi
    refine ⟨p,a,Prod.fst ∘ u,c,prot,buchi,inf,?_⟩
    intro n
    rw [← eq]
    exact (permits_iff _ _ _).mp (guard n)
  · rintro ⟨p,a,q,c,prot,bu,inf,guard⟩
    have sa := (RG.safe_iff d b g L φ v out entries ok D decode index
      (decorate b L φ p) a).mpr ⟨p,rfl,prot⟩
    exact ⟨_,_,_,RG.lift_run T B guardRG _ a q c sa bu
      (fun n => (permits_iff _ _ _).mpr (guard n)),inf,rfl⟩

omit [DecidableEq I] in
include all in
theorem termination : Algorithm1.Stops (RG.transitions T B guardRG) vs.length :=
  Algorithm1.stops _ _ all

variable (fallback : S → I → A) (defaultOK : ∀ s i, g.allowed i s (fallback s i))
  (faith : Faithful d b g L D decode) (routes : FM.Routing b g L d decode)
  (cover : Complete b g L φ v D decode) (recog : PG.Recognizes φ D)
  (Φ : LTL P) (nba : RG.Recognizes B φ v Φ)
  (goals : ∀ i p, g.goal i p ↔ LTL.Sat (L ∘ p) 0 (φ i))
  (spec : ∀ p, g.spec p ↔ LTL.Sat (L ∘ p) 0 Φ)
open FM
include ok all index faith routes cover recog defaultOK nba goals spec in
theorem sound (w) (found : solve b g L φ out entries B vs cs d = some w) :
    ∃ (machine : Machine (Memory (Fin (Size w)) K V) I S A) (q : Path S),
      pathOf b w = decorate b L φ q ∧ Nash g machine.profile q ∧
      Matches g v q ∧ g.spec q ∧
      ∀ n y, (.inl (play w n).1,y) ∈ cs → y = moveAt machine.profile q n := by
  let h := pathOf b w
  have valid := Lasso.sound (RG.transitions T B guardRG) (RG.starts T B) vs all w found
  obtain ⟨start,edges,inf⟩ := unfold_valid _ _ w valid
  have acc : RG.Accepted T B guardRG h := ⟨_,_,⟨start,edges⟩,inf,rfl⟩
  obtain ⟨⟨a,original,guard⟩,bu⟩ := RG.project T B guardRG
    (Prod.fst ∘ play w) (Prod.snd ∘ play w) ⟨start,edges⟩
  obtain ⟨q,eq,prot⟩ := (RG.safe_iff d b g L φ v out entries ok D decode index h a).mp original
  change RG.BuchiRun B ((RG.certified d b g L φ out entries).label ∘ h) _ _ at bu
  rw [eq] at bu
  obtain ⟨sat,ag⟩ := (nba (L ∘ q)).mp ⟨_,_,bu,inf⟩
  have pay : Matches g v q := fun i => (goals i q).trans (ag i)
  have pos : 0 < (loop w).length := by simp [loop]
  let clk := clock w.stem.length (loop w).length pos
  let nodes := fun j : Fin (Size w) => h j.val
  let moves := fun j : Fin (Size w) => a j.val
  have ph (n j : Nat) : h ((clk.atTime n).val+j) = h (n+j) :=
    phase h _ _ pos (fun k hk => congrArg (fun u => u.1.2) (periodic w k hk)) n j
  have now (n : Nat) : nodes (clk.atTime n) = h n := ph n 0
  have safe' (n : Nat) : (moves (clk.atTime n),nodes (clk.atTime (n+1))) ∈
      extract d (out (nodes (clk.atTime n))) (entries (nodes (clk.atTime n))) := by
    rw [now (n+1),← ph n 1]
    exact original.2 (clk.atTime n).val
  have facts := fun n => (extraction d ok b g L φ v D decode out entries index _ _ _).mp (safe' n)
  have init' : nodes clk.zero = initial b g φ := original.1
  have same (j : Nat) : q j = (nodes (clk.atTime j)).1 := by rw [now,eq]; rfl
  have ne := plan_nash b g L v D d decode clk nodes moves fallback defaultOK
    (fun n => (facts n).1) (fun n => (facts n).2.1.symm)
    ok faith routes φ q out entries index cover recog init' safe' goals same pay
  refine ⟨_,q,eq,ne,pay,(spec q).mpr sat,?_⟩
  intro n y hy
  have hm := plan_memory b g L v D d decode clk nodes moves fallback
    (fun j => (facts j).2.1.symm) q n (fun j _ => same j)
  rw [on_plan b g L v D d decode clk nodes moves fallback
    (fun j => (facts j).1) q n _ (same n) hm]
  have rep : play w (clk.atTime n).val = play w n :=
    phase (play w) _ _ pos (periodic w) n 0
  rw [← rep] at hy
  exact (permits_iff _ _ _).mp (guard (clk.atTime n).val) y hy

variable (mode : Mode) (req : Request (RG.State Q (Node b I S)) V (I → A))
  (win : V → Bool) (pick : V → V)
local notation "rules" => trial mode cs req
local notation "filtered" => restrict b d decode rules win pick
local notation "answer" => solve b g L φ out entries B vs rules filtered

-- One validated query, with a checked certificate for this very trial.
-- The old winner field is never used for a newly restricted parity game.
include all index faith routes cover recog defaultOK nba goals spec in
theorem total_correctness (checked : Verify.check filtered = true) :
    Algorithm1.Stops (RG.transitions (RG.certified filtered b g L φ out entries) B
      (fun z a => permits rules (.inl z) a)) vs.length ∧
    ((∃ w, answer = some w) ↔ Feasible b g L φ v D decode B rules filtered checked) ∧
    (answer = none ↔ ¬ Feasible b g L φ v D decode B rules filtered checked) ∧
    (answer = none → commit mode cs req answer = cs) ∧
    (∀ z e, decode z = .inl e → ∃ r, decode (pick z) = .inr r ∧
      ∀ a, (.inr z,a) ∈ rules → a = r.1.2) ∧
    ∀ w, answer = some w →
      (commit mode cs req answer = (if mode = .cumulative then req :: cs else cs)) ∧
      ∃ (machine : Machine (Memory (Fin (Size w)) K V) I S A) (q : Path S),
        pathOf b w = decorate b L φ q ∧ Nash g machine.profile q ∧
        Matches g v q ∧ g.spec q ∧
        ∀ n y, (.inl (play w n).1,y) ∈ rules → y = moveAt machine.profile q n := by
  have iffOK := complete b g L φ v D decode out entries B vs all rules filtered checked index
  refine ⟨termination b g L φ out entries B vs all rules filtered,iffOK,?_,?_,
    ?_,?_⟩
  · rw [← iffOK]
    cases answer <;> simp
  · intro h; rw [h]; cases mode <;> rfl
  · intro z e hz
    obtain ⟨r,hr,_⟩ := (faithful b d decode rules win pick g L D faith).left z _ e hz
      (Verify.unpack filtered checked z).1
    exact ⟨r,hr,picked b d decode rules win pick checked z e r hz hr⟩
  · intro w hw
    refine ⟨?_,sound b g L φ v D decode out entries B vs all rules filtered checked index
      fallback defaultOK (faithful b d decode rules win pick g L D faith)
      (routing b d decode rules win pick g L routes) cover recog Φ nba goals spec w hw⟩
    rw [hw]; cases mode <;> rfl
end Search

theorem reappears [DecidableEq R] [DecidableEq V] [DecidableEq M]
    (solver : Rules R V M → Option W) (old qs) (s : Sum R V) (a b : M)
    (past : (s,a) ∈ old) (enabled : permits (session solver .cumulative old qs) s b = true) :
    b = a :=
  ((permits_iff _ _ _).mp enabled a ((retained solver old qs).1 past)).symm

-- The invariant refers to the current accepted solution after rollback.
theorem session_valid (solver : Rules R V M → Option W) (P : Rules R V M → Prop)
    (accept : ∀ l w, solver l = some w → P l)
    (mode : Mode) (old qs) (init : P old) : P (session solver mode old qs) := by
  induction qs generalizing old with
  | nil => exact init
  | cons q qs ih =>
    rw [session]
    apply ih
    cases mode with
    | independent => exact init
    | cumulative =>
      cases h : solver (trial .cumulative old q) with
      | none => exact init
      | some w => exact accept _ w h
end CGES.Algorithm3
