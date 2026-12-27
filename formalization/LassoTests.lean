import Lasso
open CGES CGES.Lasso
namespace Tests
def edges : Nat → Tape Nat
  | 0 => [(1,false)]
  | 1 => [(2,false),(2,true)]
  | 2 => [(1,false)]
  | _ => []
def result := extract edges [0] [0,1,2]
#eval result
#guard result.map (fun w => (w.stem,loop w)) ==
  some ([(0,false)],[(1,true),(2,false)])
#guard (extract (fun _ : Nat => [(0,true)]) [0] [0]).map
  (fun w => (w.stem.length,(loop w).length)) == some (0,1)
#guard (extract (fun x : Nat => [(1,x == 0)]) [0] [0,1]).isNone
#guard (extract (fun x : Nat => [(x,x == 1)]) [0] [0,1]).isNone
#guard (extract edges [] [0,1,2]).isNone
#guard (extract (fun _ : Nat => []) [0] [0]).isNone
#guard (extract edges [3,0] [0,1,2,3]).isSome

def sys : RG.STS Bool Nat Unit where
  start := false
  label s _ := s
  out s := if s then [(1,true)] else [(0,true)]
def nba : RG.NBA Unit Unit where
  initials := [()]
  edges _ l := [((),l ())]
def vs := [((),false),((),true)]
#eval search sys nba RG.free vs
#guard (search sys nba RG.free vs).isSome
#guard (search sys nba (fun _ m => m == 0) vs).isNone
example : ∃ x, RG.Accepted sys nba RG.free x := by
  apply (search_iff sys nba RG.free vs (by rintro ⟨⟨⟩,s⟩; cases s <;> decide)).mp
  exact ⟨_,rfl⟩
end Tests
