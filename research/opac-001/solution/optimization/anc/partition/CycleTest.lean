import Main
open OPAC OPAC.Port
def testSize (p n : Nat) (f : Shape → Shape) : IO Unit := do
  let xs := parts n
  let mut pairs := #[]
  for x in xs do
    let y := f x
    if !(xs.contains y) || rankMod p y != (rankMod p x + 1)%p then
      throw (IO.userError "rank or weight")
    pairs := pairs.push (x,y)
    IO.println s!"{repr x} -> {repr y}"
    (← IO.getStdout).flush
  for x in xs do
    let mut y := x
    for i in List.range p do
      let some (_,z) := pairs.find? (fun u => u.1==y) | throw (IO.userError "missing")
      y := z
      if (y==x) != (i+1==p) then throw (IO.userError "period")
  IO.println s!"Checked all {xs.length} partitions at weight {n}"
  (← IO.getStdout).flush
def main : IO Unit := do
  testSize 5 4 (turn5 0)
  testSize 7 5 (turn7 0)
  testSize 5 9 (turn5 1)
