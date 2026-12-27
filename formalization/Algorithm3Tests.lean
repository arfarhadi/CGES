import Algorithm3
namespace CGES.Algorithm3.Tests
abbrev R := RG.State Unit Nat
abbrev C := Rules R Nat Bool
def hs : Request R Nat Bool := (.inl ((),1),true)
def gs : Request R Nat Bool := (.inr 1,true)
def reject : Request R Nat Bool := (.inl ((),0),false)

-- At 1, the requested move leads to a dead end. The other branch
-- bypasses 1. A punishment restriction removes the bypass by changing
-- which transitions are safe, exactly as a changed winner table can.
def sts (cs : C) : RG.STS Nat Bool Unit where
  start := 0
  label _ _ := true
  out
    | 0 => if permits cs (.inr 1) false then [(false,1),(true,2)] else [(false,1)]
    | 1 => [(false,1),(true,3)]
    | 2 => [(false,2)]
    | _ => []
def nba : RG.NBA Unit Unit := ⟨[()],fun _ _ => [((),true)]⟩
def test (cs : C) := Lasso.search (sts cs) nba (fun z a => permits cs (.inl z) a)
  [((),0),((),1),((),2),((),3)]

example : (test [hs]).isSome = true := by decide
example : (test [gs]).isSome = true := by decide
example : (test [gs,hs]).isNone = true := by decide
example : session test .independent [] [hs,gs] = [] := by decide
example : session test .cumulative [] [hs,gs] = [hs] := by decide
example : session test .cumulative [] [gs,hs] = [gs] := by decide
example : session test .cumulative [] [hs,reject] = [hs] := by decide
example : permits [hs] (.inl ((),1)) false = false := by decide
example : permits [hs] (.inr 1) false = true := by decide
end CGES.Algorithm3.Tests
