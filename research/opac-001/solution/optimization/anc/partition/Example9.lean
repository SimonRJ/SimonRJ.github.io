import Main
open OPAC OPAC.Port
def main : IO Unit := do
  let l := fiveLift 1 0
  for x in l.nodes do
    let y := l.f x
    if expose (l.g y) != expose x then throw (IO.userError "reverse")
    IO.println s!"{repr (expose x)} -> {repr (expose y)}"
  for x in parts 9 do
    if rankMod 5 x == 0 then IO.println s!"chosen {repr x} -> {repr (turn5 1 x)}"
  (← IO.getStdout).flush
