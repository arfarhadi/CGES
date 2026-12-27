import Certificate

namespace CGES.SafeTS
open Pos Verify
variable {V H M Q : Type} [DecidableEq V] (d : Input V)

-- Each record carries the DPA state before the proposal and the
-- numbered Eve vertex just after an observable deviation.
def keep (ds : List (Q × V)) := ds.all (fun e => d.winner e.2)
def extract (out : List (M × H)) (entries : M → List (Q × V)) :=
  out.filter (fun e => keep d (entries e.1))

def checked (out : List (M × H)) (entries : M → List (Q × V)) :=
  if check d then some (extract d out entries) else none

variable (ok : check d = true)
include ok in
theorem keep_iff (ds : List (Q × V)) :
    keep d ds = true ↔ ∀ e ∈ ds, HistoryWin (arena d ok) e.2 true := by
  unfold keep
  rw [List.all_eq_true]
  exact forall_congr' fun e => forall_congr' fun _ => ((verified d ok e.2).2 true).symm

theorem uniform (ds : List (Q × V)) :
    keep d ds = true ↔ ∃ s, (∀ v, (arena d ok).edge v (s v)) ∧
      ∀ e ∈ ds, Forces (arena d ok) s e.2 true := by
  constructor
  · intro h
    refine ⟨d.pick,fun v => (sound d ok).legal v trivial,?_⟩
    intro e he
    have w : d.winner e.2 = true := List.all_eq_true.mp h e he
    exact w ▸ (verified d ok e.2).1
  · rintro ⟨s,legal,force⟩
    exact (keep_iff d ok ds).mpr fun e he => ⟨fun _ => s,fun _ => legal,force e he⟩

theorem rejected (ds : List (Q × V)) (h : keep d ds = false) :
    ∃ e ∈ ds, Forces (arena d ok) d.pick e.2 false ∧
      ¬ HistoryWin (arena d ok) e.2 true := by
  apply Classical.byContradiction
  intro no
  have yes : keep d ds = true := by
    apply List.all_eq_true.mpr
    intro e he
    cases eq : d.winner e.2 with
    | true => rfl
    | false =>
      obtain ⟨force,w⟩ := verified d ok e.2
      rw [eq] at force w
      exact (no ⟨e,he,force,fun win => Bool.false_ne_true ((w true).mp win)⟩).elim
  exact Bool.false_ne_true (h.symm.trans yes)

omit [DecidableEq V] in
theorem no_deviation (out : List (M × H)) (entries : M → List (Q × V))
    (e : M × H) (empty : entries e.1 = []) :
    e ∈ extract d out entries ↔ e ∈ out := by
  simp [extract,empty,keep]

section CG
open FH SG PG
variable {P I S A : Type} [DecidableEq I] {m : Nat}
  (b : Basis P) (g : Game I S A) (L : S → P → Bool)
  (φ : I → LTL P) (v : I → Prop) (B : Monitor (Letter P I) Q m)

abbrev E (I S Q : Type) (m : Nat) := Vertex (Eve b I S) Q m
abbrev D (I S A Q : Type) (m : Nat) := Vertex (Adam b I S A) Q m
abbrev PV (I S A Q : Type) (m : Nat) := Sum (E b I S Q m) (D b I S A Q m)
noncomputable def nominal (h : Node b I S) : Eve b I S :=
  (h, flags (fun i => ¬ v i))

def LegalMove (h : Node b I S) (a : I → A) := ∀ i, g.allowed i h.1 (a i)

-- Least non-deviation product reachable from the initial history.
inductive Before : Node b I S → Q → Prop where
  | init : Before (initial b g φ) B.init
  | next {h q a} : Before h q → LegalMove b g h a →
      Before (advance b g L h a) ((monitor b L B).step q (nominal b v h))

variable (decode : V → PV b I S A Q m)
def Entry (h : Node b I S) (a : I → A) (q : Q) (z : V) :=
  Before b g L φ v B h q ∧ ∃ y,
    respond b g L (nominal b v h,a) y ∧
    g.step h.1 a ≠ y.1.1 ∧
    decode z = .inl (y,(monitor b L B).step q (nominal b v h),
      paint (monitor b L B) q (nominal b v h))

variable (out : Node b I S → List ((I → A) × Node b I S))
    (entries : Node b I S → (I → A) → List (Q × V))
def Exact := (∀ h a t, (a,t) ∈ out h ↔ LegalMove b g h a ∧ t = advance b g L h a) ∧
  ∀ h a q z, (q,z) ∈ entries h a ↔ Entry b g L φ v B decode h a q z

theorem extraction (index : Exact b g L φ v B decode out entries)
    (h t : Node b I S) (a : I → A) :
    (a,t) ∈ extract d (out h) (entries h) ↔
      LegalMove b g h a ∧ t = advance b g L h a ∧
      ∀ q z, Entry b g L φ v B decode h a q z → HistoryWin (arena d ok) z true := by
  rw [extract,List.mem_filter,index.1,keep_iff d ok]
  constructor
  · rintro ⟨⟨leg,eq⟩,safe⟩
    exact ⟨leg,eq,fun q z hz => safe (q,z) ((index.2 h a q z).mpr hz)⟩
  · rintro ⟨leg,eq,safe⟩
    exact ⟨⟨leg,eq⟩,fun e he => safe _ _ ((index.2 h a e.1 e.2).mp he)⟩

-- A specification-level construction. Finite lists are data; the predicate
-- Before is classical here. The executable extractor uses supplied lists.
noncomputable def buildOut (moves : List (I → A)) (h : Node b I S) := by
  classical
  exact (moves.filter (fun a => decide (LegalMove b g h a))).map
    (fun a => (a,advance b g L h a))

noncomputable def buildIndex (qs : List Q) (h : Node b I S) (a : I → A) := by
  classical
  exact (qs.flatMap fun q => d.nodes.map (Prod.mk q)).filter
    (fun e => decide (Entry b g L φ v B decode h a e.1 e.2))

omit [DecidableEq V] in
theorem built_exact (moves : List (I → A)) (qs : List Q)
    (ma : ∀ a, a ∈ moves) (mq : ∀ q, q ∈ qs) :
    Exact b g L φ v B decode (buildOut b g L moves)
      (buildIndex d b g L φ v B decode qs) := by
  constructor
  · intro h a t
    simp only [buildOut,List.mem_map,List.mem_filter,decide_eq_true_eq,Prod.mk.injEq]
    constructor
    · rintro ⟨u,⟨_,l⟩,rfl,rfl⟩; exact ⟨l,rfl⟩
    · rintro ⟨l,rfl⟩; exact ⟨a,⟨ma _,l⟩,rfl,rfl⟩
  · intro h a q z
    classical
    have mem : (q,z) ∈ qs.flatMap (fun i => d.nodes.map (Prod.mk i)) :=
      List.mem_flatMap.mpr ⟨q,mq _,List.mem_map.mpr ⟨z,d.covers _,rfl⟩⟩
    unfold buildIndex
    rw [List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun p => ⟨mem,p⟩⟩

-- Numbering must include all reachable deviation starts, even if an input
-- implementation builds only the reachable part of the parity product.
def Complete := ∀ h q a y, Before b g L φ v B h q → LegalMove b g h a →
  respond b g L (nominal b v h,a) y → g.step h.1 a ≠ y.1.1 →
  ∃ z, decode z = .inl (y,(monitor b L B).step q (nominal b v h),
    paint (monitor b L B) q (nominal b v h))

theorem safe_successor (index : Exact b g L φ v B decode out entries)
    (cover : Complete b g L φ v B decode)
    {h t : Node b I S} {a : I → A} {q : Q} {y : Eve b I S}
    (kept : (a,t) ∈ extract d (out h) (entries h))
    (prior : Before b g L φ v B h q)
    (response : respond b g L (nominal b v h,a) y)
    (change : g.step h.1 a ≠ y.1.1) :
    ∃ z, decode z = .inl (y,(monitor b L B).step q (nominal b v h),
      paint (monitor b L B) q (nominal b v h)) ∧ Forces (arena d ok) d.pick z true := by
  obtain ⟨legal,_,safe⟩ := (extraction d ok b g L φ v B decode out entries index h t a).mp kept
  obtain ⟨z,eq⟩ := cover h q a y prior legal response change
  have win := safe q z ⟨prior,y,response,change,eq⟩
  have w := ((verified d ok z).2 true).mp win
  exact ⟨z,eq,w ▸ (verified d ok z).1⟩

include ok in
theorem safe_path (index : Exact b g L φ v B decode out entries)
    (x : Path (Node b I S)) (a : Path (I → A))
    (init : x 0 = initial b g φ)
    (kept : ∀ n, (a n,x (n+1)) ∈ extract d (out (x n)) (entries (x n))) :
    ∀ n, Before b g L φ v B (x n) (run (monitor b L B) (nominal b v ∘ x) n) := by
  intro n
  induction n with
  | zero => rw [init]; exact Before.init
  | succ k ih =>
    obtain ⟨leg,eq,_⟩ := (extraction d ok b g L φ v B decode out entries index _ _ _).mp (kept k)
    rw [eq]
    exact Before.next ih leg

-- Interface between numbered Oink rows and the product. Only forward
-- preservation is needed to interpret an actual numbered play.
structure Faithful : Prop where
  evePr : ∀ z e, decode z = .inl e → d.pr z = e.2.2.val
  adamPr : ∀ z r, decode z = .inr r → d.pr z = r.2.2.val
  left : ∀ z z' e, decode z = .inl e → z' ∈ d.succ z →
    ∃ r, decode z' = .inr r ∧ first (monitor b L B) (propose b g) e r
  right : ∀ z z' r, decode z = .inr r → z' ∈ d.succ z →
    ∃ e, decode z' = .inl e ∧ second (respond b g L) r e

-- A certified winning suffix, spliced onto the original observation
-- stream at the correct DPA memory, satisfies the full LTL objective.
theorem splice (faith : Faithful d b g L B decode) (recog : Recognizes φ B)
    (x : Path (Eve b I S)) (k : Nat) (r : Path V)
    (edges : ∀ n, r (n+1) ∈ d.succ (r n))
    (won : Pos.Wins (arena d ok) r true)
    (entry : ∃ c, decode (r 0) = .inl (x k,run (monitor b L B) x k,c))
    (obs : ∀ n e, decode (r (2*n)) = .inl e → e.1 = x (k+n)) :
    ∀ i, (∀ n, (x n).2 i = true) → ¬ LTL.Sat (fun n => L (x n).1.1) 0 (φ i) := by
  let M := monitor b L B
  let N := { M with init := run M x k }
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
  have full := (resume M x k).mp suffix
  unfold M at full
  rw [label_sync,recog] at full
  exact full

include ok in
theorem punishment (index : Exact b g L φ v B decode out entries)
    (faith : Faithful d b g L B decode) (recog : Recognizes φ B)
    (hs : Path (Node b I S)) (a : Path (I → A))
    (init : hs 0 = initial b g φ)
    (safe : ∀ j, (a j,hs (j+1)) ∈ extract d (out (hs j)) (entries (hs j)))
    (n : Nat) (x : Path (Eve b I S))
    (pre : ∀ j ≤ n, x j = nominal b v (hs j))
    (response : respond b g L (x n,a n) (x (n+1)))
    (change : g.step (hs n).1 (a n) ≠ (x (n+1)).1.1)
    (r : Path V)
    (startPG : decode (r 0) = .inl (x (n+1),run (monitor b L B) x (n+1),
      paint (monitor b L B) (run (monitor b L B) x n) (x n)))
    (edges : ∀ j, r (j+1) ∈ d.succ (r j))
    (follow : ∀ j, d.owner (r j) = true → r (j+1) = d.pick (r j))
    (obs : ∀ j e, decode (r (2*j)) = .inl e → e.1 = x (n+1+j)) :
    ∀ i, (∀ j, (x j).2 i = true) → ¬ LTL.Sat (fun j => L (x j).1.1) 0 (φ i) := by
  let M := monitor b L B
  have reached := safe_path d ok b g L φ v B decode out entries index hs a init safe n
  have eq : run M x n = run M (nominal b v ∘ hs) n :=
    congrArg (fun e => e.2.1) (up_prefix M x (nominal b v ∘ hs) n pre)
  have ent : Entry b g L φ v B decode (hs n) (a n) (run M x n) (r 0) := by
    refine ⟨eq.symm ▸ reached,x (n+1),?_,change,?_⟩
    · rwa [← pre n (by omega)]
    · rw [← pre n (by omega)]
      exact startPG
  have win := ((extraction d ok b g L φ v B decode out entries index _ _ _).mp
    (safe n)).2.2 _ _ ent
  obtain ⟨force,w⟩ := verified d ok (r 0)
  rw [(w true).mp win] at force
  exact splice d ok b g L φ B decode faith recog x (n+1) r edges
    (force r rfl edges follow) ⟨_,startPG⟩ obs
end CG
end CGES.SafeTS

namespace CGES.SafeTS
open Verify Pos
variable {V M H Q : Type} [DecidableEq V] (d : Input V)

theorem checked_iff (out : List (M × H)) (entries : M → List (Q × V)) (e : M × H) :
    (∃ result, checked d out entries = some result ∧ e ∈ result) ↔
    ∃ ok : check d = true, e ∈ out ∧ ∀ z ∈ entries e.1, HistoryWin (arena d ok) z.2 true := by
  by_cases ok : check d = true
  · simp [checked,ok,extract,keep_iff d ok]
  · simp [checked,ok]

theorem greatest (ok : check d = true) (out : List (M × H))
    (entries : M → List (Q × V)) (alt : List (M × H)) :
    alt ⊆ extract d out entries ↔ alt ⊆ out ∧
      ∀ e ∈ alt, ∀ z ∈ entries e.1, HistoryWin (arena d ok) z.2 true := by
  constructor
  · intro sub
    exact ⟨fun _ h => (List.mem_filter.mp (sub h)).1,
      fun e h => (keep_iff d ok _).mp (List.mem_filter.mp (sub h)).2⟩
  · rintro ⟨sub,win⟩ e h
    exact List.mem_filter.mpr ⟨sub h,(keep_iff d ok _).mpr (win e h)⟩
end CGES.SafeTS
