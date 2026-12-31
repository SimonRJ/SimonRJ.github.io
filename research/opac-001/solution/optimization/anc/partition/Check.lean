import Main
open OPAC OPAC.Port

def main : IO Unit := do
  for i in [0:5] do
    let x : Shape := [3,1,1,1,1,1,1]
    let y := point false 9 1 (by simp [good]) (x,i)
    if point false 9 1 (by simp [good]) y != (x,i) then throw (IO.userError "failed reverse check")
    IO.println s!"{repr (x,i)} -> {repr y}"
  for r in [0:5] do
    let L := fiveLift 1 (r:Int)
    for x in L.nodes do
      let y := L.f x
      if expose (L.g y) != expose x then throw (IO.userError "failed inverse")
      IO.println s!"obs {r} {repr (expose x)} -> {repr (expose y)}"
