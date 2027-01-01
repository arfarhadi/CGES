import Algorithm3
namespace CGES.Cost
variable {α β : Type}

theorem rows (xs : List α) (f : α → List β) (b : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ b) :
    (xs.flatMap f).length ≤ xs.length * b := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    rw [Nat.add_comm]
    exact Nat.add_le_add (ih (fun x hx => h x (by simp [hx]))) (h a (by simp))

theorem runRow {H M P Q : Type} (T : RG.STS H M P) (B : RG.NBA Q P)
    (guard : RG.Guard Q H M) (u : RG.State Q H) :
    (RG.transitions T B guard u).length ≤
    (T.out u.2).length * (B.edges u.1 (T.label u.2)).length := by
  unfold RG.transitions
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ (List.length_filter_le (fun e => guard u e.1) (T.out u.2))) 
  apply rows
  intro x _
  simp

open FH FM Algorithm2
theorem portRow {U I S A : Type} [DecidableEq I] (g : Game I S A)
    (F : Machine U I S A) (ms : List (Move I A)) (x : State U S I) :
    (ports g F ms x).length ≤ ms.length := by
  unfold ports
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

theorem portEdges {U I S A : Type} [DecidableEq I] (g : Game I S A)
    (F : Machine U I S A) (ms : List (Move I A)) (xs : List (State U S I)) :
    (xs.flatMap (ports g F ms)).length ≤ xs.length * ms.length :=
  rows xs _ _ (fun x _ => portRow g F ms x)

-- Cost in units of a vertex expansion (or a stored cycle entry).
-- Each row lists the vertices visited by one BFS (or one stored cycle).
theorem sccBudget (runs : List (List α)) (r c : Nat) (hn : runs.length ≤ r)
    (hv : ∀ xs ∈ runs, xs.length ≤ r) :
    (runs.flatten.length * c ≤ r*r*c) ∧ runs.flatten.length ≤ r*r := by
  have h : runs.flatten.length ≤ r*r := by
    simpa [List.flatMap_def] using Nat.le_trans (rows runs id r hv) (Nat.mul_le_mul_right r hn)
  exact ⟨Nat.mul_le_mul_right c h,h⟩

-- A positional response chooses at most one intermediate node per source.
theorem projected {γ : Type} (sources : List α) (pick : α → List β)
    (out : β → List γ) (a : Nat) (one : ∀ x, (pick x).length ≤ 1)
    (deg : ∀ y, (out y).length ≤ a) :
    (sources.flatMap fun x => (pick x).flatMap out).length ≤ sources.length * a := by
  apply rows
  intro x _
  exact Nat.le_trans (rows (pick x) out a (fun y _ => deg y)) (Nat.le_trans (Nat.mul_le_mul_right a (one x)) (by simp))

open Algorithm3
variable {R V M W : Type} (solve : Rules R V M → Option W)

theorem sessionSpace (mode : Mode) (old : Rules R V M) (qs : List (Request R V M)) :
    (session solve mode old qs).length ≤ old.length + qs.length := by
  induction qs generalizing old with
  | nil => simp [session]
  | cons q qs ih =>
    rw [session]
    refine Nat.le_trans (ih _) ?_
    cases mode <;> simp only [commit,List.length_cons] <;> try split <;> simp <;> omega
    all_goals omega

-- Charge one unit per entry in a full trial-map copy.
-- For Java the changed submap is no larger than this list.
def copies (mode : Mode) (old : Rules R V M) : List (Request R V M) → Nat
  | [] => 0
  | q::qs => (trial mode old q).length +
    copies mode (commit mode old q (solve (trial mode old q))) qs

theorem independentCopy (old : Rules R V M) (qs : List (Request R V M)) :
    copies solve .independent old qs = qs.length := by
  induction qs generalizing old with
  | nil => rfl
  | cons q qs ih => simp [copies,trial,ih,Nat.add_comm]

def tri : Nat → Nat
  | 0 => 0
  | n+1 => tri n + (n+1)

theorem twiceTri (n : Nat) : 2 * tri n = n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tri,Nat.mul_add,ih,Nat.succ_mul n (n+1+1),Nat.mul_succ n (n+1)]
    omega

theorem copyBudget (old : Rules R V M) (qs : List (Request R V M)) :
    copies solve .cumulative old qs ≤ qs.length * old.length + tri qs.length := by
  induction qs generalizing old with
  | nil => simp [copies,tri]
  | cons q qs ih =>
    rw [copies]
    refine Nat.le_trans (Nat.add_le_add_left (ih _) _) ?_
    cases h : solve (trial .cumulative old q) <;>
      simp only [commit,trial,List.length_cons,tri,Nat.succ_mul,Nat.mul_succ] <;> omega

-- Three nested scans in computeDeviatingSuccessors. A repeated
-- destination may expose the same bucket on many iterations.
theorem suspectScans (ms : List α) (bucket : α → List β)
    (h : ∀ x ∈ ms, (bucket x).length ≤ ms.length) :
    (ms.flatMap fun _ => ms.flatMap bucket).length ≤
      ms.length * (ms.length * ms.length) :=
  rows ms _ _ (fun _ _ => rows ms bucket _ h)

def masks : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (masks n).map (true :: ·) ++ (masks n).map (false :: ·)

theorem maskCount (n : Nat) : (masks n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [masks,ih,Nat.pow_succ,Nat.mul_two]

theorem productCount (hist : List α) (n : Nat) (aut : List β) :
    (hist.flatMap fun _ => (masks n).flatMap fun _ => aut).length ≤
      hist.length * (2^n * aut.length) := by
  rw [← maskCount n]
  exact rows hist _ _ (fun _ _ => rows _ _ _ (fun _ _ => Nat.le_refl _))

-- Sequential phases, with shared storage charged separately.
def peak : List Nat → Nat
  | [] => 0
  | x::xs => max x (peak xs)

theorem batches (xs : List Nat) (b : Nat) (h : ∀ x ∈ xs, x ≤ b) :
    xs.sum ≤ xs.length*b ∧ peak xs ≤ b := by
  induction xs with
  | nil => simp [peak]
  | cons x xs ih =>
    obtain ⟨a,c⟩ := ih (fun y hy => h y (by simp [hy]))
    have e := h x (by simp)
    simp only [List.sum_cons,List.length_cons,Nat.succ_mul,peak]
    omega

theorem queryTime (old : Rules R V M) (qs : List (Request R V M))
    (work : List Nat) (b : Nat) (len : work.length = qs.length)
    (h : ∀ x ∈ work, x ≤ b) :
    work.sum + copies solve .cumulative old qs ≤
    qs.length*b + (qs.length*old.length + tri qs.length) :=
  Nat.add_le_add (by rw [← len]; exact (batches work b h).1) (copyBudget solve old qs)
end CGES.Cost

namespace CGES.Cost
theorem runGraphSpace {H M P Q : Type} (T : RG.STS H M P) (B : RG.NBA Q P)
    (guard : RG.Guard Q H M) (vs : List (RG.State Q H)) (a b : Nat)
    (ha : ∀ h, (T.out h).length ≤ a) (hb : ∀ q l, (B.edges q l).length ≤ b) :
    (vs.flatMap (RG.transitions T B guard)).length ≤ vs.length * (a*b) :=
  rows vs _ _ (fun u _ => Nat.le_trans (runRow T B guard u) (Nat.mul_le_mul (ha _) (hb _ _)))

theorem payoffBudget (u t m : Nat) (time space : List Nat)
    (ht : time.length ≤ (masks u).length) (hs : space.length ≤ (masks u).length)
    (ct : ∀ x ∈ time, x ≤ t) (cs : ∀ x ∈ space, x ≤ m) :
    time.sum ≤ 2^u*t ∧ space.sum ≤ 2^u*m ∧ peak space ≤ m := by
  rw [maskCount] at ht hs
  exact ⟨Nat.le_trans (batches time t ct).1 (Nat.mul_le_mul_right _ ht),
         Nat.le_trans (batches space m cs).1 (Nat.mul_le_mul_right _ hs),
         (batches space m cs).2⟩

open Algorithm3
theorem fullCopy {R V M W : Type} (w : W) (old : Rules R V M)
    (qs : List (Request R V M)) :
    copies (fun _ => some w) .cumulative old qs =
      qs.length*old.length + tri qs.length := by
  induction qs generalizing old with
  | nil => simp [copies,tri]
  | cons q qs ih =>
    rw [copies, ih]
    simp only [trial,commit,List.length_cons,Nat.succ_mul,Nat.mul_succ,tri]
    omega
end CGES.Cost
