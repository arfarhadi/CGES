import Compact
namespace CGES.Compact.Example
open Algorithm2 FM

-- A losing agent can leave the self-loop. The parity entry records
-- whether an even or an odd number of prescribed steps came first.
def game : Game Unit Bool Bool where
  start := false
  allowed _ _ _ := True
  step _ a := a ()
  goal _ _ := False
  spec _ := True
def pay (_ : Unit) := False
def machine : Machine (Memory Unit Bool Bool) Unit Bool Bool where
  init := .inl ((),false)
  update m s := match m with
    | .inl (_,k) => if s then .inr k else .inl ((),!k)
    | .inr z => .inr z
  output _ _ _ := false
def stay : Move Unit Bool := fun _ => false
def leave : Move Unit Bool := fun _ => true
noncomputable def x := start game pay machine
noncomputable def z := next game machine x false

theorem equilibrium : Nash game machine.profile (fun _ => false) ∧
    Matches game pay (fun _ => false) := by
  exact ⟨⟨⟨rfl,fun _ => rfl⟩,fun _ _ _ => trivial,fun _ _ _ _ _ h => h⟩,fun _ => Iff.rfl⟩

theorem branch (p : X Unit Bool Bool Bool Unit) (h : p.2.2 () = true) :
    Edge game machine p leave (next game machine p true) := by
  refine ⟨rfl,Or.inr ⟨by change true ≠ false; decide,(),true,h,trivial,?_⟩⟩
  funext i; cases i; simp [leave,replace]

theorem false_arc : arc game pay machine id (.inl ()) leave (.inr false) := by
  exact ⟨x,_,.init,rfl,branch x (by simp [x,start,SG.flag,pay]),rfl⟩

theorem true_arc : arc game pay machine id (.inl ()) leave (.inr true) := by
  have l : Live game pay machine z := .step (a := stay) .init ⟨rfl,Or.inl rfl⟩
  have h : z.2.2 () = true := by
    simp only [z,next,x,start,SG.flag]
    exact ⟨by simp [pay],false,trivial,by simp [game,replace]⟩
  exact ⟨z,_,l,rfl,branch z h,rfl⟩

theorem ambiguous : ND game pay machine id (.inl ()) leave :=
  ⟨_,_,false_arc,true_arc,by decide⟩

theorem spurious : walk game pay machine id (.inl ()) [(leave,.inr true)] ∧
    ¬ replay game machine id x [(leave,.inr true)] := by
  refine ⟨⟨true_arc,trivial⟩,?_⟩
  rintro ⟨y,e,eq,_⟩
  rw [e.1] at eq
  have bad : (Sum.inr false : Sum Unit Bool) = .inr true := eq
  contradiction
end CGES.Compact.Example
#print axioms CGES.Compact.Example.equilibrium
#print axioms CGES.Compact.Example.ambiguous
#print axioms CGES.Compact.Example.spurious
