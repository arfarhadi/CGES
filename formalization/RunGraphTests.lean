import RunGraph
open CGES CGES.RG

namespace RGTests
def sys : STS Bool Nat Unit where
  start := false
  label s _ := s
  out s := if s then [(2,true)] else [(0,true),(1,true)]

def machine : NBA Bool Unit where
  initials := [false,true]
  edges q l := if l () then [(q,true)] else [(false,false),(false,true),(true,false)]

def onlyOne : Guard Bool Bool Nat := fun _ a => a == 1
def dead : STS Bool Nat Unit := { sys with out := fun _ => [] }
def stuck : NBA Bool Unit := { machine with edges := fun _ _ => [] }

#guard starts sys machine == [(false,false),(true,false)]
#guard starts dead machine == []
#guard (starts sys {machine with initials := []}).isEmpty
#guard (transitions sys stuck free (false,false)).isEmpty
#guard (transitions sys machine (fun _ _ => false) (false,false)).isEmpty
#guard (transitions sys machine free (false,false)).length == 6
#guard transitions sys machine onlyOne (false,false) ==
  [((false,true),false),((false,true),true),((true,true),false)]
#guard transitions sys machine free (true,true) == [((true,true),true)]
#eval transitions sys machine onlyOne (false,false)

-- A nonaccepting first edge followed by accepting edges forever.
def x : Path Bool := fun n => decide (n > 0)
example : Accepted sys machine free x := by
  apply (language sys machine x).mpr
  constructor
  · refine ⟨fun n => if n = 0 then 0 else 2,rfl,?_⟩
    intro n
    cases n <;> simp [sys,x]
  · refine ⟨fun _ => false,x,⟨by decide,?_⟩,?_⟩
    · intro n
      cases n <;> simp [machine,sys,x]
    · intro n
      exact ⟨n+1,by omega,by simp [x]⟩
end RGTests
