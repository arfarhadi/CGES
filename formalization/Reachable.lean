import Completeness

namespace CGES.Numbering
open Lasso
variable {X : Type}
structure Spec (X : Type) where
  all : List X
  cover : ∀ x, x ∈ all
  seed : X → Prop
  edge : X → X → Prop
  owner : X → Bool
  priority : X → Nat

variable (s : Spec X)
inductive Reach : X → Prop where
  | start {x} : s.seed x → Reach x
  | next {x y} : Reach x → s.edge x y → Reach y

noncomputable section
open Classical
def adj (x : X) := (s.all.filter fun y => decide (s.edge x y)).map fun y => (y,false)

theorem arc (x y : X) (c : Bool) : (y,c) ∈ adj s x ↔ s.edge x y ∧ c = false := by
  simp [adj, s.cover, eq_comm (a := false)]
  constructor
  · rintro ⟨_,h,rfl,e⟩
    exact ⟨h,e⟩
  · exact fun h => ⟨y,h.1,rfl,h.2⟩

def unique : List X → List X
  | [] => []
  | x::xs => if x ∈ xs then unique xs else x :: unique xs

@[simp] theorem member (x : X) (xs : List X) : x ∈ unique xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [unique]
  | cons y ys ih =>
    rw [unique]
    split
    · rename_i h
      simp only [ih,List.mem_cons]
      exact ⟨Or.inr, fun p => p.elim (fun e => e.symm ▸ h) id⟩
    · simp [ih]

theorem distinct (xs : List X) : (unique xs).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons y ys ih =>
    rw [unique]
    split
    · exact ih
    · simp_all

def vertices := unique ((s.all.filter fun x => decide (s.seed x)).flatMap
  fun x => (explore (adj s) s.all.length x).map Prod.fst)

theorem exact_vertices (y : X) : y ∈ vertices s ↔ Reach s y := by
  simp only [vertices,member,List.mem_flatMap,List.mem_filter,decide_eq_true_eq,List.mem_map]
  constructor
  · rintro ⟨x,⟨_,hx⟩,i,hi,rfl⟩
    have path := (explored (adj s) s.all s.cover x).2.1 i hi
    suffices ∀ {u v l}, Segment (adj s) u l v → Reach s u → Reach s v from
      this path (.start hx)
    intro u v l p
    induction p with
    | nil => exact id
    | cons h _ ih => exact fun r => ih (.next r ((arc s _ _ _).mp h).1)
  · intro r
    induction r with
    | @start x h =>
      obtain ⟨l,hl⟩ := (explored (adj s) s.all s.cover x).1
      exact ⟨x,⟨s.cover x,h⟩,(x,l),hl,rfl⟩
    | @next u v _ e ih =>
      obtain ⟨x,h,⟨w,l⟩,hi,eq⟩ := ih
      change w = u at eq
      subst w
      obtain ⟨k,hk⟩ := (explored (adj s) s.all s.cover x).2.2 u v false
        ⟨l,hi⟩ ((arc s u v false).mpr ⟨e,rfl⟩)
      exact ⟨x,h,(v,k),hk,rfl⟩

abbrev Idx := Fin (vertices s).length
def decode (i : Idx s) := (vertices s).get i

theorem injective (i j : Idx s) (h : decode s i = decode s j) : i = j := by
  have p := List.pairwise_iff_getElem.mp (show (vertices s).Nodup from distinct _)
  rcases Nat.lt_trichotomy i.val j.val with lt|eq|gt
  · exact False.elim (p _ _ i.isLt j.isLt lt h)
  · exact Fin.ext eq
  · exact False.elim (p _ _ j.isLt i.isLt gt h.symm)

theorem numbered (x : X) : (∃ i, decode s i = x) ↔ Reach s x :=
  List.mem_iff_get.symm.trans (exact_vertices s x)

variable (win : Idx s → Bool) (pick : Idx s → Idx s)
theorem listed (i : Idx s) : i ∈ List.finRange (vertices s).length := by
  exact List.mem_iff_getElem.mpr ⟨i.val,by simp,by simp⟩

def rows : Verify.Input (Idx s) where
  nodes := List.finRange _
  covers := listed s
  succ i := (List.finRange _).filter fun j => decide (s.edge (decode s i) (decode s j))
  owner i := s.owner (decode s i)
  pr i := s.priority (decode s i)
  winner := win
  pick := pick

theorem edges (i j : Idx s) :
    j ∈ (rows s win pick).succ i ↔ s.edge (decode s i) (decode s j) := by
  simp [rows, listed s j]

theorem coverage (i : Idx s) (y : X) (e : s.edge (decode s i) y) :
    ∃ j ∈ (rows s win pick).succ i, decode s j = y := by
  obtain ⟨j,h⟩ := (numbered s y).mpr (.next ((numbered s _).mp ⟨i,rfl⟩) e)
  exact ⟨j,(edges s win pick i j).mpr (h.symm ▸ e),h⟩

open FH SG PG SafeTS
variable {P I S A K : Type} [DecidableEq I] {m : Nat}
  (b : Basis P) (g : Game I S A) (L : S → P → Bool)
  (φ : I → LTL P) (v : I → Prop) (B : Monitor (Letter P I) K m)
  (vs : List (PV b I S A K m)) (cov : ∀ x, x ∈ vs)

def product : Spec (PV b I S A K m) where
  all := vs
  cover := cov
  seed x := ∃ h a q, LegalMove b g h a ∧ Entry b g L φ v B id h a q x
  edge
    | .inl e, .inr r => first (monitor b L B) (propose b g) e r
    | .inr r, .inl e => second (respond b g L) r e
    | _, _ => False
  owner := Sum.elim (fun _ => true) (fun _ => false)
  priority := Sum.elim (fun e => e.2.2.val) (fun r => r.2.2.val)

variable (w : Idx (product b g L φ v B vs cov) → Bool) (p : Idx (product b g L φ v B vs cov) → Idx (product b g L φ v B vs cov))

theorem entries : Complete b g L φ v B (decode (product b g L φ v B vs cov)) := by
  intro h q a y prior legal resp change
  exact (numbered (product b g L φ v B vs cov) _).mpr (.start ⟨h,a,q,legal,prior,y,resp,change,rfl⟩)

theorem faithful : Faithful (rows (product b g L φ v B vs cov) w p) b g L B (decode (product b g L φ v B vs cov)) := by
  constructor
  · intro z e h
    change ((product b g L φ v B vs cov)).priority (decode (product b g L φ v B vs cov) z) = _
    rw [h]; rfl
  · intro z r h
    change ((product b g L φ v B vs cov)).priority (decode (product b g L φ v B vs cov) z) = _
    rw [h]; rfl
  · intro z t e h ht
    have a := (edges (product b g L φ v B vs cov) w p z t).mp ht
    rw [h] at a
    cases u : decode (product b g L φ v B vs cov) t with
    | inl x => rw [u] at a; exact False.elim a
    | inr x => rw [u] at a; exact ⟨x,rfl,a⟩
  · intro z t r h ht
    have a := (edges (product b g L φ v B vs cov) w p z t).mp ht
    rw [h] at a
    cases u : decode (product b g L φ v B vs cov) t with
    | inr x => rw [u] at a; exact False.elim a
    | inl x => rw [u] at a; exact ⟨x,rfl,a⟩

theorem routing : FM.Routing b g L (rows (product b g L φ v B vs cov) w p) (decode (product b g L φ v B vs cov)) := by
  constructor
  · intro z r h
    change ((product b g L φ v B vs cov)).owner (decode (product b g L φ v B vs cov) z) = _
    rw [h]; rfl
  · intro z r y h resp
    obtain ⟨t,ht,eq⟩ := coverage (product b g L φ v B vs cov) w p z (.inl (y,r.2.1,0)) (by
      rw [h]; exact ⟨resp,rfl,rfl⟩)
    exact ⟨t,ht,_,eq,rfl⟩

theorem eve : Completeness.FullEve b g (rows (product b g L φ v B vs cov) w p) (decode (product b g L φ v B vs cov)) := by
  constructor
  · intro z e h
    change ((product b g L φ v B vs cov)).owner (decode (product b g L φ v B vs cov) z) = _
    rw [h]; rfl
  · intro z e a h legal
    let M := monitor b L B
    obtain ⟨t,ht,eq⟩ := coverage (product b g L φ v B vs cov) w p z
      (.inr ((e.1,a),M.step e.2.1 e.1,paint M e.2.1 e.1)) (by
        rw [h]; exact ⟨⟨rfl,legal⟩,rfl,rfl⟩)
    exact ⟨t,ht,_,eq,rfl⟩

end
end CGES.Numbering
