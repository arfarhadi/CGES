import Lasso
namespace CGES.FM
open FH SafeTS
variable {I S A P V J K Q U : Type} {m : Nat}

-- One public-state transducer. Agent i reads component i of its output.
structure Machine (U I S A : Type) where
  init : U
  update : U → S → U
  output : U → S → I → A

namespace Machine
variable (F : Machine U I S A)
def read : (n : Nat) → Hist S n → U
  | 0, _ => F.init
  | n+1, h => F.update (read n (fun j => h j.castSucc)) (h (Fin.last _))

def profile : Profile I S A :=
  fun i n h => F.output (F.read n h) (h (Fin.last n)) i

def mem (p : Path S) (n : Nat) := F.read n (prefixAt p n)
theorem next (p : Path S) (n : Nat) :
    F.mem p (n+1) = F.update (F.mem p n) (p (n+1)) := rfl
theorem move (p : Path S) (n : Nat) :
    moveAt F.profile p n = F.output (F.mem p n) (p n) := rfl
end Machine

structure Clock (J : Type) where
  zero : J
  tick : J → J
def Clock.atTime (C : Clock J) : Nat → J
  | 0 => C.zero
  | n+1 => C.tick (C.atTime n)

def clock (l r : Nat) (pos : 0 < r) : Clock (Fin (l+r)) where
  zero := ⟨0,by omega⟩
  tick j := if h : j.val+1 < l+r then ⟨j.val+1,h⟩ else ⟨l,by omega⟩

theorem phase (x : Path U) (l r : Nat) (pos : 0 < r)
    (period : ∀ n ≥ l, x (n+r) = x n) (n j : Nat) :
    x (((clock l r pos).atTime n).val+j) = x (n+j) := by
  induction n generalizing j with
  | zero => rfl
  | succ k ih =>
    let i := (clock l r pos).atTime k
    have old : x (i.val+1+j) = x (k+1+j) := by
      simpa only [Nat.add_assoc] using ih (1+j)
    change x (((clock l r pos).tick i).val+j) = _
    rw [← old]
    simp only [clock]
    split
    · rfl
    · rw [show i.val+1+j = l+j+r by omega,period _ (by omega)]

-- A visible successor fixes both the residual formulas and the entire
-- suspect mask. This does not require the identity of the deviator.
variable [DecidableEq I] (b : Basis P) (g : Game I S A) (L : S → P → Bool)
theorem response_unique {a : SG.Adam b I S A} {x y : SG.Eve b I S}
    (hx : SG.respond b g L a x) (hy : SG.respond b g L a y) (e : x.1.1 = y.1.1) :
    x = y := by
  apply Prod.ext (Prod.ext e (hx.1.trans hy.1.symm))
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [hx.2.1,hy.2.1,e]

variable (v : I → Prop) (D : PG.Monitor (PG.Letter P I) K m)
  (d : Verify.Input V) (decode : V → PV b I S A K m)
  (C : Clock J) (H : J → Node b I S) (A₀ : J → I → A)
  (fallback : S → I → A)

abbrev Memory (J K V : Type) := Sum (J × K) V

-- Index the transition table by public memory and the newly observed state.
def EntryAt (j : J) (k : K) (s : S) (z : V) :=
  ∃ y, SG.respond b g L (nominal b v (H j),A₀ j) y ∧ y.1.1 = s ∧
    decode z = .inl (y,(PG.monitor b L D).step k (nominal b v (H j)),
      PG.paint (PG.monitor b L D) k (nominal b v (H j)))

def ReplyAt (z : V) (s : S) (t : V) :=
  t ∈ d.succ (d.pick z) ∧ ∃ e, decode t = .inl e ∧ e.1.1.1 = s

noncomputable def jump (base : J × K) (R : V → Prop) : Memory J K V := by
  classical
  exact if h : ∃ z, R z then .inr (Classical.choose h) else .inl base

theorem jump_spec (base : J × K) (R : V → Prop) (h : ∃ z, R z) :
    ∃ z, jump base R = .inr z ∧ R z := by
  exact ⟨_,by simp [jump,h],Classical.choose_spec h⟩

def proposed (z : V) (s : S) :=
  match decode (d.pick z) with
  | .inr a => a.1.2
  | .inl _ => fallback s

noncomputable def controller : Machine (Memory J K V) I S A := by
  classical
  let base := (C.zero,D.init)
  exact {
    init := .inl base
    update := fun u s => match u with
      | .inl (j,k) =>
        if s = g.step (H j).1 (A₀ j) then
          .inl (C.tick j,(PG.monitor b L D).step k (nominal b v (H j)))
        else jump base (EntryAt b g L v D decode H A₀ j k s)
      | .inr z => jump base (ReplyAt b d decode z s)
    output := fun u s =>
      let a := match u with
        | .inl (j,_) => A₀ j
        | .inr z => proposed b d decode fallback z s
      if ∀ i, g.allowed i s (a i) then a else fallback s }

local notation "F" => controller b g L v D d decode C H A₀ fallback
local notation "M" => PG.monitor b L D
local notation "atJ" => C.atTime

variable (defaultOK : ∀ s i, g.allowed i s (fallback s i))
  (legal : ∀ n : Nat, LegalMove b g (H (C.atTime n)) (A₀ (C.atTime n)))
  (steps : ∀ n : Nat, advance b g L (H (C.atTime n)) (A₀ (C.atTime n)) = H (C.atTime (n+1)))
include defaultOK in
theorem legal_all (i : I) : Legal g i ((F).profile i) := by
  intro n h
  unfold Machine.profile
  generalize (F).read n h = u
  rcases u with ⟨j,k⟩|z <;> simp only [controller] <;> split <;> first | apply defaultOK | apply_assumption

include legal in
theorem on_plan (p : Path S) (n : Nat) (k : K)
    (hs : p n = (H (atJ n)).1) (hm : (F).mem p n = .inl (atJ n,k)) :
    moveAt (F).profile p n = A₀ (atJ n) := by
  rw [Machine.move,hm,hs]
  have ok := legal n
  unfold LegalMove at ok
  simp [controller,ok]

include steps in
theorem plan_memory (p : Path S) (n : Nat)
    (same : ∀ j ≤ n, p j = (H (atJ j)).1) :
    (F).mem p n = .inl (atJ n,PG.run M (fun j => nominal b v (H (atJ j))) n) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Machine.next,ih (fun j hj => same j (by omega)),same _ (by omega),← steps k]
    simp [controller,advance,Clock.atTime,PG.run,PG.monitor]

include legal steps in
theorem follows (p : Path S) (init : p 0 = g.start)
    (same : ∀ j, p j = (H (atJ j)).1) : Outcome g (F).profile p := by
  refine ⟨init,fun n => ?_⟩
  have hm := plan_memory b g L v D d decode C H A₀ fallback steps p n (fun j _ => same j)
  rw [on_plan b g L v D d decode C H A₀ fallback legal p n _ (same n) hm,same n,same (n+1)]
  exact congrArg Prod.fst (steps n)

-- Completeness of the numbered Adam successor lists and owner convention.
structure Routing : Prop where
  adam : ∀ z a, decode z = .inr a → d.owner z = false
  reply : ∀ z a y, decode z = .inr a → SG.respond b g L a.1 y →
    ∃ t ∈ d.succ z, ∃ e, decode t = .inl e ∧ e.1 = y

variable [DecidableEq V] (ok : Verify.check d = true)
  (faith : Faithful d b g L D decode) (routes : Routing b g L d decode)
  (φ : I → LTL P) (p : Path S) (x : Path (SG.Eve b I S))
  (play : SG.Play b g L φ v (controller b g L v D d decode C H A₀ fallback).profile p x)

include ok faith routes play in
theorem punish_step (n : Nat) (z : V) (e : E b I S K m)
    (mem : (F).mem p n = .inr z) (dec : decode z = .inl e) (obs : e.1 = x n) :
    ∃ t, (F).mem p (n+1) = .inr t ∧ t ∈ d.succ (d.pick z) ∧
      (∃ f, decode t = .inl f ∧ f.1 = x (n+1)) ∧ d.owner (d.pick z) = false := by
  obtain ⟨a,da,edge⟩ := faith.left _ _ _ dec ((Verify.unpack d ok z).1)
  have he : a.1.1 = x n := edge.1.1.trans obs
  have ha : ∀ i, g.allowed i (p n) (a.1.2 i) := by
    rw [← (play.2 n).1,← obs]
    exact edge.1.2
  have move : moveAt (F).profile p n = a.1.2 := by
    rw [Machine.move,mem]
    simp [controller,proposed,da,ha]
  have resp := (play.2 n).2.2
  rw [move,← he] at resp
  obtain ⟨t,ht,f,hf,ef⟩ := routes.reply _ _ _ da resp
  have ex : ∃ t, ReplyAt b d decode z (p (n+1)) t :=
    ⟨t,ht,f,hf,by rw [ef,(play.2 _).1]⟩
  obtain ⟨u,hu,su,r,dr,er⟩ := jump_spec (C.zero,D.init) _ ex
  obtain ⟨r',dr',h⟩ := faith.right _ _ _ da su
  have same := Sum.inl.inj (dr'.symm.trans dr)
  subst r'
  refine ⟨u,?_,su,⟨r,dr,response_unique b g L h.1 resp (er.trans (play.2 _).1.symm)⟩,
    routes.adam _ _ da⟩
  rw [Machine.next,mem]
  exact hu

include ok faith routes play in
theorem track (k : Nat) (z : V) (e : E b I S K m)
    (mem : (F).mem p k = .inr z) (dec : decode z = .inl e) (obs : e.1 = x k) :
    ∃ r : Path V, r 0 = z ∧ (∀ j, r (j+1) ∈ d.succ (r j)) ∧
      (∀ j, d.owner (r j) = true → r (j+1) = d.pick (r j)) ∧
      ∀ j f, decode (r (2*j)) = .inl f → f.1 = x (k+j) := by
  have step := punish_step b g L v D d decode C H A₀ fallback ok faith routes φ p x play
  have inv (j : Nat) : ∃ t, (F).mem p (k+j) = .inr t ∧
      ∃ f, decode t = .inl f ∧ f.1 = x (k+j) := by
    induction j with
    | zero => exact ⟨z,mem,e,dec,obs⟩
    | succ i ih =>
      obtain ⟨t,mt,f,df,of'⟩ := ih
      obtain ⟨u,mu,_,du,_⟩ := step _ t f mt df of'
      exact ⟨u,mu,du⟩
  let Z := fun j => Classical.choose (inv j)
  have hz (j : Nat) : (F).mem p (k+j) = .inr (Z j) ∧
      ∃ f, decode (Z j) = .inl f ∧ f.1 = x (k+j) := Classical.choose_spec (inv j)
  have link (j : Nat) : Z (j+1) ∈ d.succ (d.pick (Z j)) ∧ d.owner (d.pick (Z j)) = false := by
    obtain ⟨m₁,f,df,of'⟩ := hz j
    obtain ⟨t,mt,ht,_,o⟩ := step _ _ _ m₁ df of'
    have eq : Z (j+1) = t := Sum.inr.inj ((hz (j+1)).1.symm.trans mt)
    exact ⟨eq.symm ▸ ht,o⟩
  let r := fun j => if j % 2 = 0 then Z (j/2) else d.pick (Z (j/2))
  have ev (j : Nat) : r (2*j) = Z j := by
    simp [r,show 2*j/2 = j by omega]
  have od (j : Nat) : r (2*j+1) = d.pick (Z j) := by
    simp [r,show (2*j+1)/2 = j by omega,show (2*j+1)%2 ≠ 0 by omega]
  have pair (n : Nat) : r (n+1) ∈ d.succ (r n) ∧
      (d.owner (r n) = true → r (n+1) = d.pick (r n)) := by
    have splitN : ∃ j, n = 2*j ∨ n = 2*j+1 := ⟨n/2,by omega⟩
    obtain ⟨j,rfl|rfl⟩ := splitN
    · rw [ev,od]
      exact ⟨(Verify.unpack d ok _).1,fun _ => rfl⟩
    · rw [show 2*j+1+1 = 2*(j+1) by omega,ev,od,(link j).2]
      exact ⟨(link j).1,by simp⟩
  refine ⟨r,Sum.inr.inj ((hz 0).1.symm.trans mem),fun j => (pair j).1,
    fun j => (pair j).2,?_⟩
  intro j f h
  rw [ev] at h
  obtain ⟨f',hf,eq⟩ := (hz j).2
  rw [Sum.inl.inj (h.symm.trans hf)]
  exact eq

variable (out : Node b I S → List ((I → A) × Node b I S))
  (entries : Node b I S → (I → A) → List (K × V))
  (index : Exact b g L φ v D decode out entries)
  (cover : Complete b g L φ v D decode)
  (recog : PG.Recognizes φ D)
  (init : H C.zero = initial b g φ)
  (safe : ∀ j, (A₀ (C.atTime j),H (C.atTime (j+1))) ∈
    extract d (out (H (C.atTime j))) (entries (H (C.atTime j))))

include ok faith routes play index cover recog init safe legal steps in
theorem switch (n : Nat) (pre : ∀ j ≤ n, x j = nominal b v (H (atJ j)))
    (diff : x (n+1) ≠ nominal b v (H (atJ (n+1)))) :
    ∀ i, (∀ j, (x j).2 i = true) → ¬ LTL.Sat (fun j => L (x j).1.1) 0 (φ i) := by
  have same (j : Nat) (le : j ≤ n) : p j = (H (atJ j)).1 := by
    rw [← (play.2 j).1,pre j le]; rfl
  have hm := plan_memory b g L v D d decode C H A₀ fallback steps p n same
  have mv := on_plan b g L v D d decode C H A₀ fallback legal p n _
    (same n (by omega)) hm
  have ans := (play.2 n).2.2
  have prop := (play.2 n).2.1
  rw [mv] at ans prop
  have change : g.step (H (atJ n)).1 (A₀ (atJ n)) ≠ (x (n+1)).1.1 := by
    intro e
    apply diff
    have st : g.step (x n).1.1 (A₀ (atJ n)) = (x (n+1)).1.1 := by
      rw [pre n (by omega)]; exact e
    have mask := SG.compliant b g L prop ans st
    have hist := ans.1
    change (x (n+1)).1.2 = (advance b g L (x n).1 (A₀ (atJ n))).2 at hist
    rw [pre n (by omega)] at mask hist
    rw [← steps n]
    exact Prod.ext (Prod.ext e.symm hist) mask
  let k := PG.run M x n
  have eq : PG.run M (fun j => nominal b v (H (atJ j))) n = k :=
    congrArg (fun t => t.2.1) (PG.up_prefix M x (fun j => nominal b v (H (atJ j))) n pre).symm
  rw [eq] at hm
  have prior := safe_path d ok b g L φ v D decode out entries index
    (fun j => H (atJ j)) (fun j => A₀ (atJ j)) init safe n
  have prior' : Before b g L φ v D (H (atJ n)) k := eq ▸ prior
  have ans' := ans
  rw [pre n (by omega)] at ans'
  obtain ⟨z,hz⟩ := cover _ _ _ _ prior' (legal n) ans' change
  have ex : ∃ t, EntryAt b g L v D decode H A₀ (atJ n) k (p (n+1)) t :=
    ⟨z,x (n+1),ans',(play.2 _).1,hz⟩
  obtain ⟨t,jumpT,y,resp,ys,dec⟩ := jump_spec (C.zero,D.init) _ ex
  have mem : (F).mem p (n+1) = .inr t := by
    rw [Machine.next,hm]
    have ne : p (n+1) ≠ g.step (H (atJ n)).1 (A₀ (atJ n)) := by
      rw [← (play.2 _).1]; exact Ne.symm change
    simpa only [controller,if_neg ne] using jumpT
  have ey := response_unique b g L resp ans' (ys.trans (play.2 _).1.symm)
  subst y
  obtain ⟨r,r0,edges,follow,obs⟩ := track b g L v D d decode C H A₀ fallback
    ok faith routes φ p x play _ _ _ mem dec rfl
  apply punishment d ok b g L φ v D decode out entries index faith recog
    (fun j => H (atJ j)) (fun j => A₀ (atJ j)) init safe n x pre ans change r _ edges follow obs
  rw [r0,PG.run,pre n (by omega)]
  exact dec

theorem first_difference {X : Type} (x y : Path X) (zero : x 0 = y 0) :
    x = y ∨ ∃ n, (∀ j ≤ n, x j = y j) ∧ x (n+1) ≠ y (n+1) := by
  by_cases ex : ∃ n, (∀ j ≤ n, x j = y j) ∧ x (n+1) ≠ y (n+1)
  · exact .inr ex
  left
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact zero
    | succ k => exact Classical.byContradiction fun ne => ex ⟨k,fun j le => ih j (by omega),ne⟩

include ok faith routes index cover recog init safe legal steps defaultOK in
theorem plan_nash (goals : ∀ i q, g.goal i q ↔ LTL.Sat (L ∘ q) 0 (φ i))
    (same : ∀ j, p j = (H (atJ j)).1) (pay : Matches g v p) :
    Nash g (F).profile p := by
  have start : p 0 = g.start := by
    rw [same]; exact congrArg Prod.fst init
  have run := follows b g L v D d decode C H A₀ fallback legal steps p start same
  have leg := legal_all b g L v D d decode C H A₀ fallback defaultOK
  apply (SG.nash_iff b g L φ v (F).profile p run leg pay).mpr
  intro q y hy i suspect success
  have first : y 0 = nominal b v (H (atJ 0)) := by
    rw [hy.1]; exact congrArg (nominal b v) init.symm
  rcases first_difference y (fun n => nominal b v (H (atJ n))) first with eq|⟨n,pre,diff⟩
  · have qp : q = p := by
      funext j
      rw [← (hy.2 j).1,eq,same j]; rfl
    have lose : ¬ v i := (SG.invariant b g L φ v (F).profile q y hy 0 i).mp (suspect 0)
    exact lose ((pay i).mp (qp ▸ success))
  · have lost := switch b g L v D d decode C H A₀ fallback legal steps ok faith routes
      φ q y hy out entries index cover recog init safe n pre diff i suspect
    have eq : (fun j => L (y j).1.1) = L ∘ q := by
      funext j
      rw [(hy.2 j).1]; rfl
    rw [eq] at lost
    exact lost ((goals i q).mp success)


open Lasso
abbrev Size {X : Type} (w : Witness X) := w.stem.length + (loop w).length

def pathOf (w : Witness (RG.State Q (Node b I S))) : Path (Node b I S) :=
  fun j => (Lasso.play w j).1.2

-- Store one legal safe proposal for each finite position, not a time oracle.
include ok faith routes index cover recog defaultOK in
theorem lasso_nash (finiteK : Covered K)
    (B : RG.NBA Q P) (Φ : LTL P) (nba : RG.Recognizes B φ v Φ)
    (goals : ∀ i q, g.goal i q ↔ LTL.Sat (L ∘ q) 0 (φ i))
    (spec : ∀ q, g.spec q ↔ LTL.Sat (L ∘ q) 0 Φ)
    (w : Witness (RG.State Q (Node b I S)))
    (valid : Valid (RG.transitions (RG.certified d b g L φ out entries) B RG.free)
      (RG.starts (RG.certified d b g L φ out entries) B) w) :
    Covered (Memory (Fin (Size w)) K V) ∧
    ∃ (machine : Machine (Memory (Fin (Size w)) K V) I S A) (q : Path S),
      pathOf b w = decorate b L φ q ∧ Nash g machine.profile q ∧
      Matches g v q ∧ g.spec q := by
  constructor
  · have fin : Covered (Fin (Size w)) :=
      ⟨List.finRange _,fun i => by
        apply List.mem_iff_getElem.mpr
        exact ⟨i.val,by simp,by simp⟩⟩
    exact Pos.finite_sum (pairCover fin finiteK) ⟨d.nodes,d.covers⟩
  let T := RG.certified d b g L φ out entries
  let h := pathOf b w
  obtain ⟨start,edges,inf⟩ := unfold_valid _ _ w valid
  have acc : RG.Accepted T B RG.free h := ⟨_,_,⟨start,edges⟩,inf,rfl⟩
  obtain ⟨q,a,eq,prot,global,pay⟩ :=
    (RG.correct B d b g L φ v out entries ok D decode index Φ nba goals spec h).mp acc
  have original := (RG.safe_iff d b g L φ v out entries ok D decode index h a).mpr
    ⟨q,eq,prot⟩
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
  exact ⟨_,q,eq,ne,pay,global⟩

-- Successful extraction from a complete enumeration implies a finite
-- implementation with the unique compliant state stream of this witness.
include ok faith routes index cover recog defaultOK in
theorem search_nash [DecidableEq Q] [DecidableEq (Node b I S)]
    (finiteK : Covered K) (B : RG.NBA Q P) (Φ : LTL P) (nba : RG.Recognizes B φ v Φ)
    (goals : ∀ i q, g.goal i q ↔ LTL.Sat (L ∘ q) 0 (φ i))
    (spec : ∀ q, g.spec q ↔ LTL.Sat (L ∘ q) 0 Φ)
    (vs : List (RG.State Q (Node b I S))) (all : ∀ z, z ∈ vs)
    (w : Witness (RG.State Q (Node b I S)))
    (found : search (RG.certified d b g L φ out entries) B RG.free vs = some w) :
    ∃ (U : Type) (_ : Covered U) (ctrl : Machine U I S A),
      let q := fun n => (pathOf b w n).1
      Nash g ctrl.profile q ∧ Matches g v q ∧ g.spec q ∧
        ∀ r, Outcome g ctrl.profile r → r = q := by
  let T := RG.certified d b g L φ out entries
  have valid := Lasso.sound (RG.transitions T B RG.free) (RG.starts T B) vs all w found
  obtain ⟨fin,ctrl,q,eq,ne,pay,global⟩ :=
    lasso_nash b g L v D d decode fallback defaultOK ok faith routes φ out entries
      index cover recog finiteK B Φ nba goals spec w valid
  refine ⟨_,fin,ctrl,?_⟩
  rw [eq]
  exact ⟨ne,pay,global,fun r h => outcome_unique g ctrl.profile r q h ne.1⟩
end CGES.FM
