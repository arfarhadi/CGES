import SafeTransitions
open CGES CGES.SafeTS

-- Two self-loops, odd wins at true and even wins at false.
def demo : Verify.Input Bool where
  nodes := [true,false]
  covers := by intro x; cases x <;> simp
  succ x := [x]
  owner := id
  pr x := if x then 1 else 0
  winner := id
  pick := id

def candidates := [(0,10),(1,11),(2,12),(3,13)]
def deviations : Nat → List (Nat × Bool)
  | 0 => []
  | 1 => [(0,true),(1,true)]
  | 2 => [(0,true),(1,false)]
  | _ => [(0,false)]

#guard Verify.check demo
#guard checked demo candidates deviations == some [(0,10),(1,11)]
#guard checked { demo with winner := fun _ => true } candidates deviations == none
#eval checked demo candidates deviations
