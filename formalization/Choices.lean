import Compact
namespace CGES.Choices
open Pos FH SafeTS PG SG Completeness Verify
variable {P I S A K V : Type} {m : Nat} [DecidableEq I]
  (b : Basis P) (g : Game I S A) (L : S → P → Bool)
  (φ : I → LTL P) (v : I → Prop) (D : Monitor (Letter P I) K m)
local notation "M" => monitor b L D

-- Converse of Context, restricted to initially losing agents.
def Denies (h : Node b I S) (k : K) :=
  ∀ x : Path (Eve b I S), MinEven (colours {(M) with init := k} x) →
  ∀ i, ¬ v i → (∀ j, (x j).2 i = true) →
    ¬ h.2 i (truth b (word b L x) 0) = true

omit [DecidableEq I] in
theorem transfer (h : Node b I S) (k : K) (a : I → A)
    (ctx : Denies b L v D h k) :
    Denies b L v D (advance b g L h a) ((M).step k (nominal b v h)) := by
  intro x win i lose all
  have full := (unroll (M) k (nominal b v h) x).mp win
  have deny := ctx _ full i lose (by
    intro j
    cases j with
    | zero => exact (flag (fun t => ¬ v t) i).mpr lose
    | succ j => exact all j)
  let w := word b L (push (nominal b v h) x)
  have tail : word b L x = fun j => w (1+j) := by
    funext j
    rw [Nat.add_comm]; rfl
  change ¬ update b (w 0) (h.2 i) (truth b (word b L x) 0) = true
  rw [tail,shift_truth,update_ok b w 0]
  exact deny

omit [DecidableEq I] in
theorem residual (recog : PG.Recognizes φ D) (basis : ∀ i, φ i ∈ b.xs)
    {h k} (pre : Before b g L φ v D h k) : Denies b L v D h k := by
  induction pre with
  | init =>
    intro x win i _ all sat
    change MinEven (colours (M) x) at win
    rw [label_sync,recog] at win
    exact win i all ((read_ok b _ _ _ (basis i)).mp sat)
  | next _ _ ih => exact transfer b g L v D _ _ _ ih

variable [DecidableEq V] (d : Input V) (ok : check d = true)
  (decode : V → PV b I S A K m)
theorem suffix_win (faith : Faithful d b g L D decode)
    (x : Path (Eve b I S)) (k : Nat) (q : K) (r : Path V)
    (edges : ∀ n, r (n+1) ∈ d.succ (r n))
    (won : Pos.Wins (arena d ok) r true)
    (entry : ∃ c, decode (r 0) = .inl (x k,q,c))
    (obs : ∀ n e, decode (r (2*n)) = .inl e → e.1 = x (k+n)) :
    MinEven (colours {(M) with init := q} (fun n => x (k+n))) := by
  let N := { (M) with init := q }
  obtain ⟨c,init⟩ := entry
  have even (n : Nat) : ∃ e, decode (r (2*n)) = .inl e := by
    induction n with
    | zero => exact ⟨_,init⟩
    | succ j ih =>
      obtain ⟨e,he⟩ := ih
      obtain ⟨a,ha,_⟩ := faith.left _ _ _ he (edges _)
      obtain ⟨t,ht,_⟩ := faith.right _ _ _ ha (edges _)
      rw [show 2*(j+1) = 2*j+1+1 by omega]
      exact ⟨t,ht⟩
  let u := fun n => Classical.choose (even n)
  have eu (n : Nat) : decode (r (2*n)) = .inl (u n) := Classical.choose_spec (even n)
  have odd := fun n => faith.left _ _ _ (eu n) (edges _)
  let a := fun n => Classical.choose (odd n)
  have ea := fun n => Classical.choose_spec (odd n)
  have prod : Product N (propose b g) (respond b g L) u a := by
    constructor
    · have eq := Sum.inl.inj ((eu 0).symm.trans init)
      rw [eq]
    · intro n
      obtain ⟨e,he,h⟩ := faith.right _ _ _ (ea n).1 (edges _)
      rw [show 2*n+1+1 = 2*(n+1) by omega] at he
      have eq := Sum.inl.inj (he.symm.trans (eu (n+1)))
      exact ⟨(ea n).2,eq ▸ h⟩
  have parityWin : OddWin u a := by
    have pair := (paired _ r).mp won
    change MaxOdd (fun n => d.pr (r (2*n))) (fun n => d.pr (r (2*n+1))) at pair
    have pe := fun n => faith.evePr _ _ (eu n)
    have pa (n : Nat) : d.pr (r (2*n+1)) = (a n).2.2.val := faith.adamPr _ _ (ea n).1
    unfold OddWin
    simpa only [pe,pa] using pair
  have suffix := (PG.parity _ _ _ _ _ prod).mp parityWin
  have seen : down u = fun n => x (k+n) := funext fun n => obs n _ (eu n)
  rw [seen] at suffix
  exact suffix
end CGES.Choices

namespace CGES.FM.Resolve
open FH SafeTS
variable {I S A P V J K : Type} {m : Nat}
variable [DecidableEq I] (b : Basis P) (g : Game I S A) (L : S → P → Bool)
variable (v : I → Prop) (D : PG.Monitor (PG.Letter P I) K m)
  (d : Verify.Input V) (decode : V → PV b I S A K m)
  (C : Clock J) (H : J → Node b I S) (A₀ : J → I → A)
  (fallback : S → I → A)
  (select : J → K → S → K)
-- The policy may select a different nominal DPA context on every
-- observable switch. It cannot change the continuation strategy.
noncomputable def controller : Machine (Memory J K V) I S A := by
  classical
  let base := (C.zero,D.init)
  exact {
    init := .inl base
    update := fun u s => match u with
      | .inl (j,k) =>
        if s = g.step (H j).1 (A₀ j) then
          .inl (C.tick j,(PG.monitor b L D).step k (nominal b v (H j)))
        else jump base (EntryAt b g L v D decode H A₀ j (select j k s) s)
      | .inr z => jump base (ReplyAt b d decode z s)
    output := fun u s =>
      let a := match u with
        | .inl (j,_) => A₀ j
        | .inr z => proposed b d decode fallback z s
      if ∀ i, g.allowed i s (a i) then a else fallback s }

local notation "F" => controller b g L v D d decode C H A₀ fallback select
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
  have hm := plan_memory b g L v D d decode C H A₀ fallback select steps p n (fun j _ => same j)
  rw [on_plan b g L v D d decode C H A₀ fallback select legal p n _ (same n) hm,same n,same (n+1)]
  exact congrArg Prod.fst (steps n)

variable [DecidableEq V] (ok : Verify.check d = true)
  (faith : Faithful d b g L D decode) (routes : Routing b g L d decode)
  (φ : I → LTL P) (p : Path S) (x : Path (SG.Eve b I S))
  (play : SG.Play b g L φ v (controller b g L v D d decode C H A₀ fallback select).profile p x)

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
  have step := punish_step b g L v D d decode C H A₀ fallback select ok faith routes φ p x play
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

variable (basis : ∀ i, φ i ∈ b.xs)
  (valid : ∀ j k s, Before b g L φ v D (H j) k →
    Before b g L φ v D (H j) (select j k s))
include ok faith routes play index cover recog init safe legal steps basis valid in
theorem switch (n : Nat) (pre : ∀ j ≤ n, x j = nominal b v (H (atJ j)))
    (diff : x (n+1) ≠ nominal b v (H (atJ (n+1)))) :
    ∀ i, (∀ j, (x j).2 i = true) → ¬ LTL.Sat (fun j => L (x j).1.1) 0 (φ i) := by
  have same (j : Nat) (le : j ≤ n) : p j = (H (atJ j)).1 := by
    rw [← (play.2 j).1,pre j le]; rfl
  have hm := plan_memory b g L v D d decode C H A₀ fallback select steps p n same
  have mv := on_plan b g L v D d decode C H A₀ fallback select legal p n _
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
  let q := select (atJ n) k (p (n+1))
  have ctx : Before b g L φ v D (H (atJ n)) q := valid _ _ _ prior'
  obtain ⟨z,hz⟩ := cover _ _ _ _ ctx (legal n) ans' change
  have ex : ∃ t, EntryAt b g L v D decode H A₀ (atJ n) q (p (n+1)) t :=
    ⟨z,x (n+1),ans',(play.2 _).1,hz⟩
  obtain ⟨t,jumpT,y,resp,ys,dec⟩ := jump_spec (C.zero,D.init) _ ex
  have mem : (F).mem p (n+1) = .inr t := by
    rw [Machine.next,hm]
    have ne : p (n+1) ≠ g.step (H (atJ n)).1 (A₀ (atJ n)) := by
      rw [← (play.2 _).1]; exact Ne.symm change
    simpa only [controller,if_neg ne] using jumpT
  have ey := response_unique b g L resp ans' (ys.trans (play.2 _).1.symm)
  subst y
  obtain ⟨r,r0,edges,follow,obs⟩ := track b g L v D d decode C H A₀ fallback select
    ok faith routes φ p x play _ _ _ mem dec rfl
  have ent : Entry b g L φ v D decode (H (atJ n)) (A₀ (atJ n)) q (r 0) :=
    ⟨ctx,x (n+1),ans',change,by rw [r0]; exact dec⟩
  have win := ((extraction d ok b g L φ v D decode out entries index _ _ _).mp
    (safe n)).2.2 _ _ ent
  obtain ⟨force,w⟩ := Verify.verified d ok (r 0)
  rw [(w true).mp win] at force
  have suffix := Choices.suffix_win b g L D d ok decode faith x (n+1)
    ((M).step q (nominal b v (H (atJ n)))) r edges (force r rfl edges follow)
    ⟨_,by rw [r0]; exact dec⟩ obs
  intro i all sat
  have lose : ¬ v i := (SG.invariant b g L φ v (F).profile p x play 0 i).mp (all 0)
  have deny := Choices.transfer b g L v D _ _ (A₀ (atJ n))
    (Choices.residual b g L φ v D recog basis ctx) _ suffix i lose (fun j => all _)
  let tail := fun j => p (n+1+j)
  have hist := SG.history b g L φ v (F).profile p x play n
  rw [pre n (by omega)] at hist
  change H (atJ n) = decorate b L φ p n at hist
  have wordEq : Completeness.word b L (fun j => x (n+1+j)) = L ∘ tail := by
    funext j; simp only [Completeness.word,Function.comp_apply,tail,(play.2 _).1]
  rw [hist,wordEq] at deny
  apply deny
  apply (Completeness.table_tail b g L φ basis p n tail i (A₀ (atJ n))).mpr
  have eq : Completeness.stitch p n tail = p := by
    funext j
    simp only [Completeness.stitch,tail]
    split
    · rfl
    · congr 1; omega
  rw [eq]
  have oe : (fun j => L (x j).1.1) = L ∘ p := by
    funext j; rw [(play.2 j).1]; rfl
  rwa [oe] at sat

include ok faith routes index cover recog init safe legal steps defaultOK basis valid in
theorem all_choices_nash (goals : ∀ i q, g.goal i q ↔ LTL.Sat (L ∘ q) 0 (φ i))
    (same : ∀ j, p j = (H (atJ j)).1) (pay : Matches g v p) :
    Nash g (F).profile p := by
  have start : p 0 = g.start := by
    rw [same]; exact congrArg Prod.fst init
  have run := follows b g L v D d decode C H A₀ fallback select legal steps p start same
  have leg := legal_all b g L v D d decode C H A₀ fallback select defaultOK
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
  · have lost := switch b g L v D d decode C H A₀ fallback select legal steps ok faith routes
      φ q y hy out entries index cover recog init safe basis valid n pre diff i suspect
    have eq : (fun j => L (y j).1.1) = L ∘ q := by
      funext j
      rw [(hy.2 j).1]; rfl
    rw [eq] at lost
    exact lost ((goals i q).mp success)


-- The union used by deviationStates, restricted to the public successor.
def Offered (j : J) (s : S) (z : V) :=
  s ≠ g.step (H j).1 (A₀ j) ∧ ∃ q, Before b g L φ v D (H j) q ∧
    EntryAt b g L v D decode H A₀ j q s z

-- Resolve all nonempty rows simultaneously. A single observed state
-- must have one chosen reply, even for indistinguishable deviations.
omit [DecidableEq V] in
theorem realize (inj : ∀ z t, decode z = decode t → z = t)
    (choose : J → K → S → V)
    (policy : ∀ j k s, (∃ z, Offered b g L v D decode H A₀ φ j s z) →
      Offered b g L v D decode H A₀ φ j s (choose j k s)) :
    ∃ sel : J → K → S → K,
      (∀ j k s, Before b g L φ v D (H j) k →
        Before b g L φ v D (H j) (sel j k s)) ∧
      ∀ j k s, (∃ z, Offered b g L v D decode H A₀ φ j s z) →
        (controller b g L v D d decode C H A₀ fallback sel).update (.inl (j,k)) s =
          .inr (choose j k s) := by
  classical
  have one : ∀ j k s, ∃ q, (Before b g L φ v D (H j) k →
      Before b g L φ v D (H j) q) ∧
      ((∃ z, Offered b g L v D decode H A₀ φ j s z) →
        EntryAt b g L v D decode H A₀ j q s (choose j k s)) := by
    intro j k s
    by_cases h : ∃ z, Offered b g L v D decode H A₀ φ j s z
    · obtain ⟨_,q,hq,e⟩ := policy j k s h
      exact ⟨q,fun _ => hq,fun _ => e⟩
    · exact ⟨k,id,fun e => False.elim (h e)⟩
  let sel := fun j k s => Classical.choose (one j k s)
  refine ⟨sel,fun j k s => (Classical.choose_spec (one j k s)).1,?_⟩
  intro j k s h
  have diff := (policy j k s h).1
  have e : EntryAt b g L v D decode H A₀ j (sel j k s) s (choose j k s) :=
    (Classical.choose_spec (one j k s)).2 h
  obtain ⟨t,eq,y,r,ys,dt⟩ := jump_spec (C.zero,D.init) _ (Exists.intro _ e)
  obtain ⟨u,p,us,du⟩ := e
  have same := response_unique b g L r p (ys.trans us.symm)
  subst u
  have et := inj _ _ (dt.trans du.symm)
  rw [et] at eq
  simpa only [controller,if_neg diff] using eq
end CGES.FM.Resolve
