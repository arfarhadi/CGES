import Positional
namespace CGES.Verify
open Pos
variable {V : Type} [DecidableEq V]

structure Input (V : Type) where
  nodes : List V
  covers : ∀ x, x ∈ nodes
  succ : V → List V
  owner : V → Bool
  pr : V → Nat
  winner : V → Bool
  pick : V → V

variable (d : Input V)
def moves (x : V) := if d.owner x = d.winner x then [d.pick x] else d.succ x

-- Search below the priority of t. The search result is independently
-- checked as a forward-closed cut, so soundness needs no trust in search.
def grow (t : V) (seen : List V) : Nat → List V
  | 0 => seen
  | k+1 =>
    let next := (seen.flatMap (moves d)).filter fun y =>
      decide (d.pr y ≤ d.pr t) && !(seen.contains y)
    if next.isEmpty then seen else grow t ((d.nodes.filter fun y => next.contains y) ++ seen) k

def validCut (t : V) (seen : List V) : Bool :=
  decide (t ∈ seen) && seen.all fun x => (moves d x).all fun y =>
    decide (d.pr y ≤ d.pr t → y ∈ seen ∧ y ≠ t)

def check : Bool :=
  d.nodes.all fun x =>
    decide (d.pick x ∈ d.succ x) &&
    ((moves d x).all fun y => decide (d.winner y = d.winner x)) &&
    (decide (player (d.pr x) = d.winner x) || validCut d x (grow d x [x] d.nodes.length))

def Safe (t : V) : Prop :=
  ∃ seen : List V, t ∈ seen ∧ ∀ x ∈ seen, ∀ y ∈ moves d x,
    d.pr y ≤ d.pr t → y ∈ seen ∧ y ≠ t

theorem unpack (ok : check d = true) (x : V) :
    d.pick x ∈ d.succ x ∧ (∀ y ∈ moves d x, d.winner y = d.winner x) ∧
    (player (d.pr x) ≠ d.winner x → Safe d x) := by
  have h := List.all_eq_true.mp ok x (d.covers x)
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    validCut] at h
  exact ⟨h.1.1,h.1.2,fun ne => ⟨_,h.2.resolve_left ne⟩⟩

def arena (ok : check d = true) : Arena V where
  owner := d.owner
  pr := d.pr
  edge x y := y ∈ d.succ x
  total x := ⟨_,(unpack d ok x).1⟩

theorem allowed (ok : check d = true) (x y : V)
    (h : Step (arena d ok) d.winner d.pick x y) : y ∈ moves d x := by
  unfold moves
  split
  next e => exact List.mem_singleton.mpr (h.2 e)
  next => exact h.1

def Often (x : Path V) (t : V) := ∀ n, ∃ j ≥ n, x j = t

omit [DecidableEq V] in
theorem recurrent (x : Path V) :
    ∃ t, Often x t ∧ ∃ n, ∀ j ≥ n, d.pr (x j) ≤ d.pr t := by
  classical
  have tail (l : List V) : ∃ n, ∀ j ≥ n, x j ∈ l → Often x (x j) := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons a l ih =>
      obtain ⟨n,h⟩ := ih
      by_cases o : Often x a
      · refine ⟨n,?_⟩
        intro j hj mem
        rcases List.mem_cons.mp mem with e|e
        · rw [e]; exact o
        · exact h j hj e
      · have ex : ∃ k, ∀ j ≥ k, x j ≠ a := by
          exact Classical.byContradiction fun no => o fun k =>
            Classical.byContradiction fun miss => no ⟨k,fun j hj e => miss ⟨j,hj,e⟩⟩
        obtain ⟨k,hk⟩ := ex
        exact ⟨max k n,fun j hj m => h j (by omega)
          ((List.mem_cons.mp m).resolve_left (hk j (by omega)))⟩
  obtain ⟨n,h⟩ := tail d.nodes
  let l := d.nodes.filter (fun t => decide (Often x t))
  have mem (j : Nat) (hj : j ≥ n) : x j ∈ l :=
    List.mem_filter.mpr ⟨d.covers _,decide_eq_true (h j hj (d.covers _))⟩
  have ne : l ≠ [] := fun e => by have a := mem n (by omega); rw [e] at a; simp at a
  let G : Arena V := ⟨fun _ _ => True,d.owner,d.pr,fun v => ⟨v,trivial⟩⟩
  obtain ⟨t,ht,m⟩ := Pos.maximum G l ne
  exact ⟨t,of_decide_eq_true (List.mem_filter.mp ht).2,n,fun j hj => m _ (mem j hj)⟩

theorem sound (ok : check d = true) :
    Cert (arena d ok) (fun _ => True) d.winner d.pick := by
  have cl (x y : V) (h : Step (arena d ok) d.winner d.pick x y) :=
    (unpack d ok x).2.1 y (allowed d ok x y h)
  refine ⟨fun x _ => (unpack d ok x).1,fun x y _ => cl x y,?_⟩
  intro x _ st
  have same (n : Nat) : d.winner (x n) = d.winner (x 0) := by
    induction n with
    | zero => rfl
    | succ k ih => exact (cl _ _ (st k)).trans ih
  obtain ⟨t,hit,N,hN⟩ := recurrent d x
  obtain ⟨j,hj,e⟩ := hit N
  refine ⟨d.pr t,?_,?_,N,hN⟩
  · rw [← same j,e]
    apply Classical.byContradiction
    intro ne
    obtain ⟨seen,base,closed⟩ := (unpack d ok t).2.2 ne
    have stay (k : Nat) : x (j+k) ∈ seen := by
      induction k with
      | zero => simpa [e]
      | succ k ih => exact (closed _ ih _ (allowed d ok _ _ (st (j+k))) (hN _ (by omega))).1
    obtain ⟨i,hi,eq⟩ := hit (j+1)
    have bad := (closed _ (stay (i-j-1)) _ (allowed d ok _ _ (st _)) (hN _ (by omega))).2
    exact bad (by rwa [show j+(i-j-1)+1 = i by omega])
  · intro n
    obtain ⟨i,hi,ei⟩ := hit n
    exact ⟨i,hi,congrArg d.pr ei⟩

theorem verified (ok : check d = true) (z : V) :
    Forces (arena d ok) d.pick z (d.winner z) ∧
    ∀ p, HistoryWin (arena d ok) z p ↔ d.winner z = p := by
  have force := force_region _ (sound d ok) z
  have leg := fun v => (sound d ok).legal v trivial
  refine ⟨force,fun p => ⟨no_counter _ _ leg z _ p force,?_⟩⟩
  rintro rfl
  exact ⟨fun _ => d.pick,fun _ => leg,force⟩
end CGES.Verify

namespace CGES.Verify
open Pos
variable {V : Type} [DecidableEq V] (d : Input V)

def unseen (l : List V) := d.nodes.filter (fun v => decide (v ∉ l))

theorem decrease (l a : List V) (x : V) (hx : x ∈ a) (new : x ∉ l) :
    (unseen d (a ++ l)).length < (unseen d l).length := by
  have eq : unseen d (a ++ l) = (unseen d l).filter (fun v => decide (v ∉ a)) := by
    unfold unseen
    rw [List.filter_filter]
    apply List.filter_congr
    intro v _
    by_cases h : v ∈ l <;> by_cases k : v ∈ a <;> simp [h,k]
  rw [eq]
  exact List.length_filter_lt_length_iff_exists.mpr
    ⟨x,List.mem_filter.mpr ⟨d.covers _,decide_eq_true new⟩,by simp [hx]⟩

theorem grow_safe (t : V) (safe : Safe d t) :
    validCut d t (grow d t [t] d.nodes.length) = true := by
  obtain ⟨cut,ht,closed⟩ := safe
  have aux (n : Nat) (l : List V) (start : t ∈ l) (sub : l ⊆ cut)
      (fuel : (unseen d l).length < n) : validCut d t (grow d t l n) = true := by
    induction n generalizing l with
    | zero => omega
    | succ k ih =>
      let next := (l.flatMap (moves d)).filter fun y =>
        decide (d.pr y ≤ d.pr t) && !(l.contains y)
      have spec (y : V) : y ∈ next ↔
          (∃ x ∈ l, y ∈ moves d x) ∧ d.pr y ≤ d.pr t ∧ y ∉ l := by
        simp [next,List.mem_flatMap]
      let a := d.nodes.filter fun y => next.contains y
      have ha (y : V) : y ∈ a ↔ y ∈ next := by simp [a,d.covers]
      rw [grow]
      change validCut d t (if next.isEmpty then l else grow d t (a ++ l) k) = true
      split
      next empty =>
        simp only [validCut,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
        refine ⟨start,?_⟩
        intro x hx y hy le
        refine ⟨?_,(closed _ (sub hx) _ hy le).2⟩
        apply Classical.byContradiction
        intro miss
        have mem := (spec y).mpr ⟨⟨x,hx,hy⟩,le,miss⟩
        rw [List.isEmpty_iff.mp empty] at mem
        contradiction
      next nonempty =>
        obtain ⟨x,hx⟩ : ∃ x, x ∈ next := by
          cases h : next with
          | nil => simp [h] at nonempty
          | cons x xs => exact ⟨x,by simp⟩
        have lt := decrease d l a x ((ha x).mpr hx) ((spec x).mp hx).2.2
        apply ih _ (List.mem_append.mpr (.inr start)) _ (by omega)
        intro y hy
        rcases List.mem_append.mp hy with h|h
        · obtain ⟨⟨z,hz,edge⟩,le,_⟩ := (spec y).mp ((ha y).mp h)
          exact (closed _ (sub hz) _ edge le).1
        · exact sub h
  have le : (unseen d []).length ≤ d.nodes.length := List.length_filter_le _ _
  have lt := decrease d [] [t] t (by simp) (by simp)
  exact aux _ _ (by simp) (by simpa using ht) (Nat.lt_of_lt_of_le lt le)

def Reach (t y : V) := ∃ (l : Nat) (x : Path V), x 0 = t ∧ x l = y ∧
  ∀ i, i < l → x (i+1) ∈ moves d (x i) ∧ d.pr (x (i+1)) ≤ d.pr t

omit [DecidableEq V] in
theorem extend (t x y : V) (r : Reach d t x) (e : y ∈ moves d x)
    (le : d.pr y ≤ d.pr t) : Reach d t y := by
  obtain ⟨l,p,h0,hl,h⟩ := r
  refine ⟨l+1,fun j => if j ≤ l then p j else y,by simp [h0],by simp [Nat.not_succ_le_self],?_⟩
  intro i hi
  by_cases eq : i = l
  · subst i; simp [hl,e,le,Nat.not_succ_le_self]
  · simpa [show i ≤ l by omega,show i+1 ≤ l by omega] using h i (by omega)

-- Soundness and completeness use the original graph, independently of check.
def graph (tot : ∀ x, ∃ y, y ∈ d.succ x) : Arena V :=
  ⟨fun x y => y ∈ d.succ x,d.owner,d.pr,tot⟩

variable (tot : ∀ x, ∃ y, y ∈ d.succ x)
omit [DecidableEq V] in
theorem good_cut (c : Cert (graph d tot) (fun _ => True) d.winner d.pick)
    (t : V) (bad : player (d.pr t) ≠ d.winner t) : Safe d t := by
  classical
  let l := d.nodes.filter (fun y => decide (Reach d t y))
  have mem (y : V) : y ∈ l ↔ Reach d t y := by simp [l,d.covers]
  refine ⟨l,(mem t).mpr ⟨0,fun _ => t,rfl,rfl,by simp⟩,?_⟩
  intro x hx y edge le
  have r := (mem x).mp hx
  refine ⟨(mem y).mpr (extend d t x y r edge le),?_⟩
  intro eq
  subst y
  obtain ⟨k,p,h0,hk,h⟩ := r
  let q := fun i => p (i % (k+1))
  have start : q 0 = t := by simp [q,h0]
  have st (i : Nat) : Step (graph d tot) d.winner d.pick (q i) (q (i+1)) := by
    have e : q (i+1) ∈ moves d (q i) := by
      have m : i % (k+1) < k+1 := Nat.mod_lt _ (by omega)
      have next : (i+1) % (k+1) = (i % (k+1)+1) % (k+1) := by
        rw [Nat.mod_add_mod]
      unfold q
      rw [next]
      by_cases last : i % (k+1) = k
      · simpa [last,h0,hk] using edge
      · rw [Nat.mod_eq_of_lt (show i % (k+1)+1 < k+1 by omega)]
        exact (h _ (by omega)).1
    unfold moves at e
    split at e
    next same =>
      have pick := List.mem_singleton.mp e
      exact ⟨pick.symm ▸ c.legal (q i) trivial,fun _ => pick⟩
    next diff => exact ⟨e,fun same => (diff same).elim⟩
  have wins : Wins (graph d tot) q (player (d.pr t)) := by
    refine ⟨d.pr t,rfl,?_,0,?_⟩
    · intro n
      refine ⟨n*(k+1),by rw [Nat.mul_add,Nat.mul_one]; omega,?_⟩
      simp [graph,q,h0]
    · intro j _
      change d.pr (p (j % (k+1))) ≤ d.pr t
      have m : j % (k+1) < k+1 := Nat.mod_lt _ (by omega)
      cases eq : j % (k+1) with
      | zero => simp [h0]
      | succ i => exact (h i (by omega)).2
  exact bad ((unique_winner _ q wins (c.win q (fun _ => trivial) st)).trans
    (congrArg d.winner start))

theorem check_iff :
    check d = true ↔ Cert (graph d tot) (fun _ => True) d.winner d.pick := by
  constructor
  · exact fun ok => sound d ok
  · intro c
    apply List.all_eq_true.mpr
    intro x _
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,List.all_eq_true]
    refine ⟨⟨c.legal x trivial,?_⟩,?_⟩
    · intro y h
      apply c.closed x y trivial
      unfold moves at h
      split at h
      next same =>
        have e := List.mem_singleton.mp h
        subst y
        exact ⟨c.legal _ trivial,fun _ => rfl⟩
      next diff => exact ⟨h,fun e => (diff e).elim⟩
    · by_cases eq : player (d.pr x) = d.winner x
      · exact .inl eq
      · exact .inr (grow_safe d x (good_cut d tot c x eq))
end CGES.Verify
