import Profile
open CGES CGES.FM
namespace ProfileTests
def phases (l r : Nat) (h : 0 < r) := (List.range 9).map
  (fun i => ((clock l r h).atTime i).val)
#guard phases 2 3 (by decide) == [0,1,2,3,4,2,3,4,2]
#guard phases 0 1 (by decide) == [0,0,0,0,0,0,0,0,0]
#eval phases 2 3 (by decide)
-- Small executable test of the public history reader with a latched alarm.
def test : Machine Bool Bool Bool Bool where
  init := false
  update alarm nextState := alarm || nextState
  output alarm _ i := alarm && i
#guard moveAt test.profile (fun _ => false) 6 true == false
#guard moveAt test.profile (fun n => decide (n = 2)) 1 true == false
#guard moveAt test.profile (fun n => decide (n = 2)) 2 true == true
#guard moveAt test.profile (fun n => decide (n = 2)) 6 true == true
#guard moveAt test.profile (fun n => decide (n = 2)) 6 false == false
end ProfileTests
