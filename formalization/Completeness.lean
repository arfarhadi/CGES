import Profile

namespace CGES.Completeness
open FH SafeTS PG SG
variable {I S A P K Q V X : Type} {m : Nat}

theorem shift_sat (w : LTL.Word P) (k : Nat) (f : LTL P) (n : Nat) :
    LTL.Sat (fun j => w (k+j)) n f ↔ LTL.Sat w (k+n) f := by
  induction f generalizing n with
  | untilF a b ha hb =>
    simp only [LTL.Sat,ha,hb]
    constructor
    · rintro ⟨j,le,atJ,pre⟩
      refine ⟨k+j,by omega,atJ,?_⟩
      intro i lo hi
      have h := pre (i-k) (by omega) (by omega)
      rwa [show k+(i-k) = i by omega] at h
    · rintro ⟨j,le,atJ,pre⟩
      refine ⟨j-k,by omega,?_,fun i lo hi => pre (k+i) (by omega) (by omega)⟩
      rwa [show k+(j-k) = j by omega]
  | _ => simp_all only [LTL.Sat,Nat.add_assoc]

theorem shift_truth (b : Basis P) (w : LTL.Word P) (k : Nat) :
    truth b (fun j => w (k+j)) 0 = truth b w k := by
  funext t
  apply Bool.eq_iff_iff.mpr
  simpa [truth] using shift_sat w k t.val 0

def push (x : X) (p : Path X) : Path X
  | 0 => x
  | n+1 => p n

theorem unroll (M : Monitor X K m) (q : K) (x : X) (p : Path X) :
    MinEven (colours {M with init := M.step q x} p) ↔
    MinEven (colours {M with init := q} (push x p)) := by
  have eq : (fun n => push x p (1+n)) = p := by
    funext n
    rw [Nat.add_comm]; rfl
  have h := resume {M with init := q} (push x p) 1
  rw [eq] at h
  exact h

variable (b : Basis P) (g : Game I S A) (L : S → P → Bool)
  (φ : I → LTL P) (v : I → Prop) (D : Monitor (Letter P I) K m)
local notation "M" => monitor b L D
def word (x : Path (Eve b I S)) : LTL.Word P := fun j => L (x j).1.1

-- The same residual table describes the objective after ANY nominal
-- prefix leading to this history node, even if DPA memories differ.
def Context (h : Node b I S) (k : K) :=
  ∀ x : Path (Eve b I S),
    (∀ i, (∀ j, (x j).2 i = true) →
      ¬ h.2 i (truth b (word b L x) 0) = true) →
    MinEven (colours {(M) with init := k} x)

theorem context_step (h : Node b I S) (k : K) (a : I → A)
    (ctx : Context b L D h k) :
    Context b L D (advance b g L h a) ((M).step k (nominal b v h)) := by
  intro x hx
  apply (unroll (M) k (nominal b v h) x).mpr
  apply ctx
  intro i all
  have deny := hx i (fun j => all (j+1))
  let w := word b L (push (nominal b v h) x)
  have tail : word b L x = fun j => w (1+j) := by
    funext j
    rw [Nat.add_comm]; rfl
  change ¬ update b (w 0) (h.2 i) (truth b (word b L x) 0) = true at deny
  rw [tail,shift_truth,update_ok b w 0] at deny
  exact deny

theorem contexts (recog : PG.Recognizes φ D) (basisOK : ∀ i, φ i ∈ b.xs)
    {h k} (pre : Before b g L φ v D h k) : Context b L D h k := by
  induction pre with
  | init =>
    intro x deny
    change MinEven (colours (M) x)
    rw [label_sync,recog]
    intro i all sat
    exact deny i all ((read_ok b _ _ _ (basisOK i)).mpr sat)
  | next _ _ ih => exact context_step b g L v D _ _ _ ih

def stitch (p : Path S) (n : Nat) (tail : Path S) : Path S :=
  fun i => if i ≤ n then p i else tail (i-(n+1))

theorem later (p : Path S) (n : Nat) (tail : Path S) (j : Nat) :
    stitch p n tail (n+1+j) = tail j := by simp [stitch,show ¬ n+1+j ≤ n by omega,Nat.add_sub_cancel_left]

theorem same_move (σ : Profile I S A) (p q : Path S) (n : Nat)
    (h : ∀ i ≤ n, p i = q i) : moveAt σ p n = moveAt σ q n := by
  have eq : prefixAt p n = prefixAt q n := by
    funext j
    exact h _ (Nat.le_of_lt_succ j.isLt)
  unfold moveAt
  rw [eq]

theorem table_tail (basisOK : ∀ i, φ i ∈ b.xs) (p : Path S) (n : Nat) (tail : Path S) (i : I)
    (a : I → A) :
    (advance b g L (decorate b L φ p n) a).2 i (truth b (L ∘ tail) 0) = true ↔
      LTL.Sat (L ∘ stitch p n tail) 0 (φ i) := by
  let w := L ∘ stitch p n tail
  have eq : L ∘ tail = fun j => w (n+1+j) := by
    funext j
    simp [w,later]
  have pre (j : Nat) (hj : j ≤ n) : w j = (L ∘ p) j := by simp [w,stitch,hj]
  have same (j : Nat) (hj : j ≤ n) :
      code b (L ∘ p) (φ i) j = code b w (φ i) j := by
    induction j with
    | zero => rfl
    | succ k ih => rw [code,code,pre k (by omega),ih (by omega)]
  change update b ((L ∘ p) n) (code b (L ∘ p) (φ i) n) (truth b (L ∘ tail) 0) = true ↔ _
  rw [eq,shift_truth,← pre n (by omega),same n (by omega),update_ok]
  -- Use the storage basis for the original goal.
  exact code_ok b w _ (basisOK i) n

variable [DecidableEq I] (σ : Profile I S A) (p : Path S)
  (ne : Nash g σ p) (pay : Matches g v p)

include ne pay in
theorem no_gain (q : Path S) (i : I) (lose : ¬ v i) (start : q 0 = g.start)
    (steps : ∀ j, Compatible g σ q i j) : ¬ g.goal i q := by
  have hs (j : Nat) : Suspect g v σ q i j :=
    (suspect_prefix g v σ q i j).mpr ⟨lose,fun k _ => steps k⟩
  obtain ⟨_,τ,legal,run⟩ := (persistent_iff g v σ q ne.2.1 start i).mp hs
  exact fun win => lose ((pay i).mp (ne.2.2 i τ legal q run win))

include ne pay in
theorem continuation_win (basisOK : ∀ i, φ i ∈ b.xs)
    (goals : ∀ i q, g.goal i q ↔ LTL.Sat (L ∘ q) 0 (φ i))
    (n : Nat) (k : K) (x : Path (Eve b I S))
    (ctx : Context b L D (decorate b L φ p n) k)
    (entry : respond b g L (nominal b v (decorate b L φ p n),moveAt σ p n) (x 0))
    (resp : ∀ j, respond b g L
      (x j,moveAt σ (stitch p n (fun t => (x t).1.1)) (n+1+j)) (x (j+1))) :
    MinEven (colours {(M) with init := (M).step k (nominal b v (decorate b L φ p n))} x) := by
  let tail := fun j => (x j).1.1
  let q := stitch p n tail
  have pre (j : Nat) (hj : j ≤ n) : q j = p j := if_pos hj
  apply context_step b g L v D _ _ (moveAt σ p n) ctx x
  intro i all sat
  obtain ⟨old,act,allowed,edge⟩ := (entry.2.1 i).mp (all 0)
  have lose := (flag (fun t => ¬ v t) i).mp old
  have steps (j : Nat) : Compatible g σ q i j := by
    by_cases hj : j ≤ n
    · unfold Compatible
      rw [same_move σ q p j (fun t ht => pre t (by omega)),pre _ hj]
      by_cases last : j = n
      · subst j
        rw [show q (n+1) = tail 0 from later p n tail 0]
        exact ⟨act,allowed,edge⟩
      · refine ⟨moveAt σ p j i,ne.2.1 i j (prefixAt p j),?_⟩
        have e : replace (moveAt σ p j) i (moveAt σ p j i) = moveAt σ p j := by
          funext u
          by_cases h : u = i <;> simp [replace,h]
        rw [e,pre _ (by omega),ne.1.2]
    · obtain ⟨t,rfl⟩ : ∃ t, j = n+1+t := ⟨j-(n+1),by omega⟩
      obtain ⟨_,a,ha,ea⟩ := ((resp t).2.1 i).mp (all (t+1))
      have s (u : Nat) : q (n+1+u) = tail u := later _ _ _ _
      unfold Compatible
      rw [s t,show n+1+t+1 = n+1+(t+1) by omega,s (t+1)]
      exact ⟨a,ha,ea⟩
  apply no_gain g v σ p ne pay q i lose ((pre 0 (by omega)).trans ne.1.1) steps
  exact (goals i q).mpr ((table_tail b g L φ basisOK p n tail i (moveAt σ p n)).mp sat)

-- The numbered game must allow every legal Eve proposal. This is a local
-- edge coverage condition. It makes no claim about who wins.
variable [DecidableEq V] (d : Verify.Input V) (ok : Verify.check d = true)
    (decode : V → PV b I S A K m)
structure FullEve : Prop where
  owner : ∀ z e, decode z = .inl e → d.owner z = true
  moves : ∀ z e a, decode z = .inl e → LegalMove b g e.1.1 a →
    ∃ t ∈ d.succ z, ∃ r, decode t = .inr r ∧ r.1.2 = a

def state (z : V) : S :=
  match decode z with
  | .inl e => e.1.1.1
  | .inr a => a.1.1.1.1

def replay (n : Nat) (l : List V) (z : V) : Path S :=
  stitch p n (fun j => state b decode ((z::l).getD (2*(l.length/2)-2*j) z))

omit [DecidableEq V] in
theorem past_length (r : Path V) (n : Nat) : (Pos.past r n).length = n := by
  induction n <;> simp_all [Pos.past]

omit [DecidableEq V] in
theorem past_get (r : Path V) (n i : Nat) (hi : i ≤ n) :
    (r n :: Pos.past r n)[n-i]? = some (r i) := by
  induction n with
  | zero => have : i = 0 := by omega
            subst i; rfl
  | succ k ih =>
    by_cases e : i = k+1
    · subst i; simp
    · rw [show k+1-i = (k-i)+1 by omega,List.getElem?_cons_succ]
      exact ih (by omega)

omit [DecidableEq I] [DecidableEq V] in
theorem replay_ok (r : Path V) (n j : Nat) :
    moveAt σ (replay b p decode n (Pos.past r (2*j)) (r (2*j))) (n+1+j) =
    moveAt σ (stitch p n (fun t => state b decode (r (2*t)))) (n+1+j) := by
  apply same_move
  intro i hi
  by_cases le : i ≤ n
  · simp [replay,stitch,le]
  · obtain ⟨t,eq⟩ : ∃ t, i = n+1+t := ⟨i-(n+1),by omega⟩
    rw [eq,replay,later,later,past_length,show 2*j/2 = j by omega,List.getD_eq_getElem?_getD,past_get _ _ _ (by omega)]
    rfl

variable (full : FullEve b g d decode) (faith : Faithful d b g L D decode)
include full ne ok in
theorem strategy (n : Nat) :
    ∃ f : List V → V → V, (∀ l z, f l z ∈ d.succ z) ∧
      ∀ l z e, decode z = .inl e →
      ∃ a, decode (f l z) = .inr a ∧
        a.1.2 = moveAt σ (replay b p decode n l z) (n+1+l.length/2) := by
  have aux (l : List V) (z : V) :
      ∃ t ∈ d.succ z, ∀ e, decode z = .inl e →
        ∃ a, decode t = .inr a ∧
          a.1.2 = moveAt σ (replay b p decode n l z) (n+1+l.length/2) := by
    cases hz : decode z with
    | inr a => exact ⟨_,(Verify.unpack d ok z).1,fun e h => by contradiction⟩
    | inl e =>
      let j := n+1+l.length/2
      have current : replay b p decode n l z j = e.1.1.1 := by
        unfold j replay
        rw [later]
        -- At an Eve turn the number of earlier vertices is even.
        rw [Nat.sub_self,List.getD_eq_getElem?_getD]
        simp [state,hz]
      have leg : LegalMove b g e.1.1 (moveAt σ (replay b p decode n l z) j) := by
        intro i
        rw [← current]
        exact ne.2.1 i j (prefixAt _ _)
      obtain ⟨t,ht,info⟩ := full.moves z e _ hz leg
      exact ⟨t,ht,fun _ _ => info⟩
  exact ⟨fun l z => Classical.choose (aux l z),
    fun l z => (Classical.choose_spec (aux l z)).1,
    fun l z => (Classical.choose_spec (aux l z)).2⟩

variable (recog : PG.Recognizes φ D) (basisOK : ∀ i, φ i ∈ b.xs)
  (goals : ∀ i q, g.goal i q ↔ LTL.Sat (L ∘ q) 0 (φ i))

include full faith ne pay ok recog basisOK goals in
theorem entry_win (n : Nat) (k : K) (z : V)
    (ent : Entry b g L φ v D decode (decorate b L φ p n) (moveAt σ p n) k z) :
    Pos.HistoryWin (Verify.arena d ok) z true := by
  obtain ⟨prior,y,resp,_,init⟩ := ent
  obtain ⟨f,legal,action⟩ := strategy b g σ p ne d ok decode full n
  refine ⟨f,legal,?_⟩
  intro r start edges follow
  rw [← start] at init
  have even (j : Nat) : ∃ e, decode (r (2*j)) = .inl e := by
    induction j with
    | zero => exact ⟨_,init⟩
    | succ i ih =>
      obtain ⟨e,he⟩ := ih
      obtain ⟨a,ha,_⟩ := faith.left _ _ _ he (edges (2*i))
      obtain ⟨t,ht,_⟩ := faith.right _ _ _ ha (edges (2*i+1))
      rw [show 2*(i+1) = 2*i+1+1 by omega]
      exact ⟨t,ht⟩
  let u := fun j => Classical.choose (even j)
  have eu (j : Nat) : decode (r (2*j)) = .inl (u j) := Classical.choose_spec (even j)
  have odd := fun j => faith.left _ _ _ (eu j) (edges (2*j))
  let a := fun j => Classical.choose (odd j)
  have ea := fun j => Classical.choose_spec (odd j)
  let N := {(M) with init := (M).step k (nominal b v (decorate b L φ p n))}
  have base := Sum.inl.inj ((eu 0).symm.trans init)
  have prod : Product N (propose b g) (respond b g L) u a := by
    constructor
    · rw [base]
    · intro j
      obtain ⟨e,he,h⟩ := faith.right _ _ _ (ea j).1 (edges (2*j+1))
      rw [show 2*j+1+1 = 2*(j+1) by omega] at he
      have eq := Sum.inl.inj (he.symm.trans (eu (j+1)))
      exact ⟨(ea j).2,eq ▸ h⟩
  have moves (j : Nat) : (a j).1.2 =
      moveAt σ (stitch p n (fun t => (down u t).1.1)) (n+1+j) := by
    obtain ⟨s,hs,eq⟩ := action (Pos.past r (2*j)) _ _ (eu j)
    rw [← follow _ (full.owner _ _ (eu j))] at hs
    have same : a j = s := Sum.inr.inj ((ea j).1.symm.trans hs)
    have seen : (fun t => state b decode (r (2*t))) = fun t => (down u t).1.1 := by
      funext t
      simp [state,eu,down]
    rw [same,eq,past_length,show 2*j/2 = j by omega,replay_ok,seen]
  have win : OddWin u a := by
    apply (PG.parity _ _ _ _ _ prod).mpr
    apply continuation_win b g L φ v D σ p ne pay basisOK goals n k (down u)
      (contexts b g L φ v D recog basisOK prior)
    · unfold down; rw [base]; exact resp
    · intro j
      have h := (prod.2 j).2.1
      have eq : (a j).1 = (down u j,moveAt σ
          (stitch p n (fun t => (down u t).1.1)) (n+1+j)) :=
        Prod.ext (prod.2 j).1.1.1 (moves j)
      rw [eq] at h
      exact h
  apply (Pos.paired _ r).mpr
  change MaxOdd (fun j => d.pr (r (2*j))) (fun j => d.pr (r (2*j+1)))
  have pe := fun j => faith.evePr _ _ (eu j)
  have pa (j : Nat) : d.pr (r (2*j+1)) = (a j).2.2.val := faith.adamPr _ _ (ea j).1
  simp only [pe,pa]
  exact win

include full faith ne pay ok recog basisOK goals in
theorem protected_run : RG.Protected d b g L φ v ok D decode p (moveAt σ p) := by
  refine ⟨⟨ne.1.1,fun n => ⟨fun i => ne.2.1 i n (prefixAt p n),ne.1.2 n⟩⟩,?_⟩
  exact entry_win b g L φ v D σ p ne pay d ok decode full faith recog basisOK goals

variable (out : Node b I S → List ((I → A) × Node b I S))
  (entries : Node b I S → (I → A) → List (K × V))
  (index : Exact b g L φ v D decode out entries)
  (B : RG.NBA Q P) (Φ : LTL P) (nba : RG.Recognizes B φ v Φ)
  (spec : ∀ q, g.spec q ↔ LTL.Sat (L ∘ q) 0 Φ)
local notation "T" => RG.certified d b g L φ out entries

include full faith ne pay ok recog basisOK goals index nba spec in
theorem accepted (global : g.spec p) :
    RG.Accepted T B RG.free (decorate b L φ p) := by
  apply (RG.correct B d b g L φ v out entries ok D decode index Φ nba goals spec _).mpr
  exact ⟨p,moveAt σ p,rfl,
    protected_run b g L φ v D σ p ne pay d ok decode full faith recog basisOK goals,
    global,pay⟩

variable [DecidableEq Q] [DecidableEq (Node b I S)]
  (vs : List (RG.State Q (Node b I S))) (all : ∀ z, z ∈ vs)

include full faith ok recog basisOK goals index nba spec all in
theorem nash_search
    (existsNE : ∃ s r, Nash g s r ∧ Matches g v r ∧ g.spec r) :
    ∃ w, Lasso.search T B RG.free vs = some w := by
  obtain ⟨s,r,h,payoff,global⟩ := existsNE
  have acc := accepted b g L φ v D s r h payoff d ok decode full faith recog basisOK goals
    out entries index B Φ nba spec global
  exact (Lasso.search_iff T B RG.free vs all).mpr ⟨_,acc⟩

include full faith ok recog basisOK goals index nba spec all in
theorem failure_excludes_ne (fail : Lasso.search T B RG.free vs = none) :
    ¬ ∃ s r, Nash g s r ∧ Matches g v r ∧ g.spec r := by
  intro h
  obtain ⟨w,hw⟩ := nash_search b g L φ v D d ok decode full faith recog basisOK goals
    out entries index B Φ nba spec vs all h
  rw [fail] at hw
  contradiction

-- Combine the new implication with the finite-memory implementation theorem.
include full faith ok recog basisOK goals index nba spec all in
theorem synthesis_iff
    (fallback : S → I → A) (legal : ∀ s i, g.allowed i s (fallback s i))
    (routes : FM.Routing b g L d decode) (cover : Complete b g L φ v D decode)
    (finiteK : Covered K) :
    (∃ s r, Nash g s r ∧ Matches g v r ∧ g.spec r) ↔
      ∃ w, Lasso.search T B RG.free vs = some w := by
  constructor
  · exact nash_search b g L φ v D d ok decode full faith recog basisOK goals
      out entries index B Φ nba spec vs all
  · rintro ⟨w,hw⟩
    obtain ⟨U,fin,ctrl,ne,payoff,global,_⟩ :=
      FM.search_nash b g L v D d decode fallback legal ok faith routes φ out entries
        index cover recog finiteK B Φ nba goals spec vs all w hw
    exact ⟨ctrl.profile,_,ne,payoff,global⟩

-- No enumeration is required from the caller for the mathematical
-- finite-memory consequence. The new path need not equal the original.
omit [DecidableEq Q] [DecidableEq (Node b I S)] in
include full faith ok recog basisOK goals index nba spec in
theorem finite_memory
    (hs : Covered S) (hi : Covered I) (hq : Covered Q)
    (fallback : S → I → A) (legal : ∀ s i, g.allowed i s (fallback s i))
    (routes : FM.Routing b g L d decode) (cover : Complete b g L φ v D decode)
    (finiteK : Covered K)
    (existsNE : ∃ s r, Nash g s r ∧ Matches g v r ∧ g.spec r) :
    ∃ (U : Type) (_ : Covered U) (ctrl : FM.Machine U I S A) (q : Path S),
      Nash g ctrl.profile q ∧ Matches g v q ∧ g.spec q := by
  classical
  obtain ⟨vertices,hv⟩ := (RG.finite_cges B d b g L φ out entries RG.free hs hi hq).1
  obtain ⟨w,hw⟩ := nash_search b g L φ v D d ok decode full faith recog basisOK goals
    out entries index B Φ nba spec vertices hv existsNE
  obtain ⟨U,fin,ctrl,hn,hp,hg,_⟩ :=
    FM.search_nash b g L v D d decode fallback legal ok faith routes φ out entries
      index cover recog finiteK B Φ nba goals spec vertices hv w hw
  exact ⟨U,fin,ctrl,_,hn,hp,hg⟩
end CGES.Completeness
