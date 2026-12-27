import Algorithm2

namespace CGES.Compact
open Algorithm2 FM
variable {J K V S I A R : Type} [DecidableEq I]
  (g : Game I S A) (v : I → Prop) (F : Machine (Memory J K V) I S A)
  (rg : J → R)

abbrev X (J K V S I : Type) := State (Memory J K V) S I
def view (x : X J K V S I) : Sum R V := (display x).map rg id

inductive Live : X J K V S I → Prop where
  | init : Live (start g v F)
  | step {x a y} : Live x → Edge g F x a y → Live y

theorem live_iff (xs : List (X J K V S I)) (all : ∀ x, x ∈ xs) (x) :
    Live g v F x ↔ Numbering.Reach (graph g v F xs all) x := by
  constructor
  · intro h
    induction h with
    | init => exact .start rfl
    | step _ e ih => exact .next ih ⟨_,e⟩
  · intro h
    induction h with
    | start e => change _ = start g v F at e; rw [e]; exact .init
    | next _ e ih => obtain ⟨a,h⟩ := e; exact .step ih h

-- A move labels the joint action, including the deviating component.
def arc (r : Sum R V) (a : Move I A) (s : Sum R V) :=
  ∃ x y, Live g v F x ∧ view rg x = r ∧ Edge g F x a y ∧ view rg y = s

def Stable := ∀ x z a y, Live g v F x → Live g v F z →
  view rg x = view rg z → Edge g F z a y →
  ∃ u, Edge g F x a u ∧ view rg u = view rg y

def ND (r : Sum R V) (a : Move I A) :=
  ∃ s t, arc g v F rg r a s ∧ arc g v F rg r a t ∧ s ≠ t

theorem nd_iff (r : Sum R V) (a : Move I A) :
    ND g v F rg r a ↔ ∃ x z y u, Live g v F x ∧ Live g v F z ∧
      view rg x = r ∧ view rg z = r ∧ x ≠ z ∧
      Edge g F x a y ∧ Edge g F z a u ∧ view rg y ≠ view rg u := by
  constructor
  · rintro ⟨s,t,⟨x,y,hx,ex,e,rfl⟩,⟨z,u,hz,ez,f,rfl⟩,ne⟩
    refine ⟨x,z,y,u,hx,hz,ex,ez,?_,e,f,ne⟩
    intro eq; subst z
    exact ne (congrArg (view rg) (deterministic g F e f rfl))
  · rintro ⟨x,z,y,u,hx,hz,ex,ez,_,e,f,ne⟩
    exact ⟨_,_,⟨x,y,hx,ex,e,rfl⟩,⟨z,u,hz,ez,f,rfl⟩,ne⟩

def Uniform := ∀ x z a y, Live g v F x → Live g v F z →
  view rg x = view rg z → Edge g F z a y → ∃ u, Edge g F x a u

theorem criterion : Stable g v F rg ↔ Uniform g v F rg ∧ ∀ r a, ¬ ND g v F rg r a := by
  constructor
  · intro st
    constructor
    · intro x z a y hx hz eq e
      obtain ⟨u,h,_⟩ := st x z a y hx hz eq e
      exact ⟨u,h⟩
    · rintro r a ⟨s,t,⟨x,y,hx,ex,e,rfl⟩,⟨z,u,hz,ez,f,rfl⟩,ne⟩
      obtain ⟨w,h,hw⟩ := st x z a u hx hz (ex.trans ez.symm) f
      exact ne ((congrArg (view rg) (deterministic g F e h rfl)).trans hw)
  · rintro ⟨un,det⟩ x z a y hx hz eq e
    obtain ⟨u,h⟩ := un x z a y hx hz eq e
    refine ⟨u,h,Classical.byContradiction fun ne => ?_⟩
    exact det _ a ⟨_,_,⟨x,u,hx,eq,h,rfl⟩,⟨z,y,hz,rfl,e,rfl⟩,ne⟩

-- Visible words record each joint move and the next displayed node.
abbrev Word (I A R V : Type) := List (Move I A × Sum R V)
def walk : Sum R V → Word I A R V → Prop
  | _, [] => True
  | r, (a,s)::w => arc g v F rg r a s ∧ walk s w

def replay : X J K V S I → Word I A R V → Prop
  | _, [] => True
  | x, (a,s)::w => ∃ y, Edge g F x a y ∧ view rg y = s ∧ replay y w

theorem project (x) (hx : Live g v F x) (w) :
    replay g F rg x w → walk g v F rg (view rg x) w := by
  induction w generalizing x with
  | nil => exact fun _ => trivial
  | cons p w ih =>
    obtain ⟨a,s⟩ := p
    rintro ⟨y,e,rfl,h⟩
    exact ⟨⟨x,y,hx,rfl,e,rfl⟩,ih y (.step hx e) h⟩

theorem exact_iff : Stable g v F rg ↔ ∀ x, Live g v F x → ∀ w,
    walk g v F rg (view rg x) w ↔ replay g F rg x w := by
  constructor
  · intro st x hx w
    refine ⟨?_,project g v F rg x hx w⟩
    induction w generalizing x with
    | nil => exact fun _ => trivial
    | cons p w ih =>
      obtain ⟨a,s⟩ := p
      rintro ⟨⟨z,y,hz,eq,e,rfl⟩,h⟩
      obtain ⟨u,f,hu⟩ := st x z a y hx hz eq.symm e
      exact ⟨u,f,hu,ih u (.step hx f) (hu.symm ▸ h)⟩
  · intro exactness x z a y hx hz eq e
    obtain ⟨u,h,hu,_⟩ := (exactness x hx [(a,view rg y)]).mp
      ⟨⟨z,y,hz,eq.symm,e,rfl⟩,trivial⟩
    exact ⟨u,h,hu⟩

-- The label sequence determines a unique candidate internal run.
noncomputable def run (x : X J K V S I) (a : Path (Move I A)) : Path (X J K V S I)
  | 0 => x
  | n+1 => let z := run x a n
           next g F z (g.step z.2.1 (a n))

def Guarded (x : X J K V S I) (a : Path (Move I A)) (r : Path (Sum R V)) :=
  ∀ n, view rg (run g F x a n) = r n ∧
    Edge g F (run g F x a n) (a n) (run g F x a (n+1))

theorem guarded_iff (x a r) : Guarded g F rg x a r ↔
    ∃ p : Path (X J K V S I), p 0 = x ∧ ∀ n, view rg (p n) = r n ∧
      Edge g F (p n) (a n) (p (n+1)) := by
  constructor
  · exact fun h => ⟨run g F x a,rfl,h⟩
  · rintro ⟨p,hp,h⟩
    have eq : p = run g F x a := by
      funext n
      induction n with
      | zero => exact hp
      | succ n ih => rw [(h n).2.1,ih]; rfl
    subst p; exact h

theorem infinite (st : Stable g v F rg) (x) (hx : Live g v F x) (a r) :
    Guarded g F rg x a r ↔ view rg x = r 0 ∧
      ∀ n, arc g v F rg (r n) (a n) (r (n+1)) := by
  constructor
  · intro h
    have live : ∀ n, Live g v F (run g F x a n) := by
      intro n
      induction n with
      | zero => exact hx
      | succ n ih => exact .step ih (h n).2
    exact ⟨(h 0).1,fun n => ⟨_,_,live n,(h n).1,(h n).2,(h (n+1)).1⟩⟩
  · rintro ⟨init,h⟩
    have step : ∀ n, Live g v F (run g F x a n) → view rg (run g F x a n) = r n →
        Edge g F (run g F x a n) (a n) (run g F x a (n+1)) ∧
        view rg (run g F x a (n+1)) = r (n+1) := by
      intro n l eq
      obtain ⟨z,y,hz,ez,e,ey⟩ := h n
      obtain ⟨u,f,hu⟩ := st _ z _ y l hz (eq.trans ez.symm) e
      have ue : u = run g F x a (n+1) := f.1
      rw [← ue]
      exact ⟨f,hu.trans ey⟩
    have inv : ∀ n, Live g v F (run g F x a n) ∧ view rg (run g F x a n) = r n := by
      intro n
      induction n with
      | zero => exact ⟨hx,init⟩
      | succ n ih =>
        have t := step n ih.1 ih.2
        exact ⟨.step ih.1 t.1,t.2⟩
    exact fun n => ⟨(inv n).2,(step n (inv n).1 (inv n).2).1⟩

-- A visible PG identifier already determines the memory. With a fixed
-- public state, the suspect mask cannot change the destination.
theorem pg_unique (z : V) (a : Move I A)
    (obs : ∀ x, Live g v F x → view rg x = .inr z → ∀ y, Live g v F y →
      view rg y = .inr z → x.2.1 = y.2.1) : ¬ ND g v F rg (.inr z) a := by
  rintro ⟨s,t,⟨x,y,hx,ex,e,rfl⟩,⟨u,w,hu,eu,f,rfl⟩,ne⟩
  have mem : ∀ p : X J K V S I, view rg p = .inr z → p.1 = .inr z := by
    rintro ⟨m,q⟩
    cases m <;> simp [view,display]
  apply ne
  rw [e.1,f.1]
  simp only [view,display,next,mem x ex,mem u eu,obs x hx ex u hu eu]


-- No choice of a displayed prescription can recover conflicting outputs.
theorem main_iff :
    (∃ f : Sum R V → Move I A, ∀ x, Live g v F x → f (view rg x) = main F x) ↔
    ∀ x z, Live g v F x → Live g v F z → view rg x = view rg z → main F x = main F z := by
  classical
  constructor
  · rintro ⟨f,h⟩ x z hx hz eq
    rw [← h x hx,← h z hz,eq]
  · intro same
    let P := fun r => ∃ x, Live g v F x ∧ view rg x = r
    refine ⟨fun r => if h : P r then main F (Classical.choose h)
      else main F (start g v F),?_⟩
    intro x hx
    have h : P (view rg x) := ⟨x,hx,rfl⟩
    simp only [dif_pos h]
    exact same _ x (Classical.choose_spec h).1 hx (Classical.choose_spec h).2

-- With unique nominal progress and unique PG observations, any
-- branching must be a non-prescribed label at an RG vertex.
theorem only_deviations
    (obs : ∀ z x, Live g v F x → view rg x = .inr z → ∀ y, Live g v F y →
      view rg y = .inr z → x.2.1 = y.2.1)
    (plan : R → Move I A) (succ : R → R)
    (nom : ∀ x r, Live g v F x → view rg x = .inl r →
      view rg (next g F x (g.step x.2.1 (plan r))) = .inl (succ r))
    (r a) (nd : ND g v F rg r a) : ∃ j, r = .inl j ∧ a ≠ plan j := by
  cases r with
  | inr z => exact False.elim (pg_unique g v F rg z a (obs z) nd)
  | inl j =>
    refine ⟨j,rfl,?_⟩
    intro eq
    subst a
    obtain ⟨s,t,⟨x,y,hx,ex,e,rfl⟩,⟨u,w,hu,eu,f,rfl⟩,ne⟩ := nd
    apply ne
    rw [e.1,f.1,nom x j hx ex,nom u j hu eu]

end CGES.Compact
