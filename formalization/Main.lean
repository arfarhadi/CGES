import Certificate
open CGES.Verify
namespace Oink
abbrev Parse := Except String
def nat (s : String) : Parse Nat := match s.toNat? with | some n => .ok n | none => .error s!"invalid number {s}"
def bit (s : String) : Parse Bool := do
  let n ← nat s
  unless n ≤ 1 do throw "expected player 0 or 1"
  return n == 1

def wordsOf (s : String) := (s.split Char.isWhitespace).filter (!·.isEmpty)
def rows (name text : String) : Parse (Nat × List (List String)) := do
  let parts := (text.trim.splitOn ";")
  unless parts.getLast? == some "" do throw "missing final semicolon"
  let header :: body := parts.dropLast.map wordsOf | throw "missing header"
  let [tag,sz] := header | throw "bad header"
  unless tag == name do throw s!"expected {name}"
  return (← nat sz,body)

def idx (n i : Nat) : Parse (Fin n) :=
  if h : i < n then .ok ⟨i,h⟩ else .error s!"vertex {i} out of range"

structure Row (n : Nat) where
  pr : Nat
  owner : Bool
  edges : List (Fin n)
structure Answer (n : Nat) where
  winner : Bool
  move : Option (Fin n)

def gameRow (n : Nat) (r : List String) : Parse (Fin n × Row n) := do
  let id :: p :: o :: es :: label := r | throw "bad vertex row"
  unless label.isEmpty || ((String.intercalate " " label).startsWith "\"" &&
      (String.intercalate " " label).endsWith "\"") do throw "bad label"
  let edges ← (es.splitOn ",").mapM fun s => do idx n (← nat s)
  return (← idx n (← nat id),⟨← nat p,← bit o,edges⟩)

def solRow (n : Nat) (r : List String) : Parse (Fin n × Answer n) := do
  let id :: w :: rest := r | throw "bad solution row"
  let a ← match rest with
    | [] => pure none
    | [s] => do pure (some (← idx n (← nat s)))
    | _ => throw "extra strategy fields"
  return (← idx n (← nat id),⟨← bit w,a⟩)

def table {α : Type} (n : Nat) (xs : List (Fin n × α)) : Parse (Fin n → α) := do
  let sorted := (xs.mergeSort (fun a b => a.1.val ≤ b.1.val)).toArray
  if h : sorted.size = n then
    let get := fun i : Fin n => sorted[i.val]'(by omega)
    for i in List.finRange n do
      unless (get i).1 == i do throw s!"duplicate or missing ID near {i.val}"
    return fun i => (get i).2
  else throw "row count mismatch"

def validate (game sol : String) : Parse Nat := do
  let (ng,gs) ← rows "parity" game
  let (ns,ss) ← rows "paritysol" sol
  let n := gs.length
  unless n > 0 && (ng == n || ng+1 == n) && (ns == n || ns+1 == n) do
    throw "invalid size (expected vertex count or maximum ID)"
  let g ← table n (← gs.mapM (gameRow n))
  let a ← table n (← ss.mapM (solRow n))
  for i in List.finRange n do
    let row := g i
    let ans := a i
    if row.edges.isEmpty then throw s!"dead end {i.val}"
    if row.owner == ans.winner && ans.move.isNone then throw s!"missing strategy at {i.val}"
    if let some j := ans.move then
      unless row.edges.contains j do throw s!"illegal move at {i.val}"
  let d : Input (Fin n) := {
    nodes := List.finRange n
    covers := fun i => by
      apply List.mem_iff_getElem.mpr
      exact ⟨i.val,by simp,by simp⟩
    succ := fun i => (g i).edges
    owner := fun i => (g i).owner
    pr := fun i => (g i).pr
    winner := fun i => (a i).winner
    pick := fun i => (a i).move.getD ((g i).edges.headD i) }
  unless check d do throw "invalid winning region or losing cycle under proposed strategy"
  return n
end Oink

def main (args : List String) : IO UInt32 := do
  let [pg,sol] := args | IO.eprintln "usage: oinkcheck GAME.pg SOLUTION.sol"; return 2
  match Oink.validate (← IO.FS.readFile pg) (← IO.FS.readFile sol) with
  | .ok n => IO.println s!"ACCEPT {n} vertices"; return 0
  | .error msg => IO.eprintln s!"REJECT {msg}"; return 1
