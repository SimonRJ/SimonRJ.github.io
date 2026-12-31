import Main
open OPAC OPAC.Port
def trial (s : Bool) (n : Nat) (r : Int) (h : good s n) (x : Shape) (i : Nat) : IO Unit := do
  let start ← IO.monoMsNow
  let fn := point s n r h
  let y := fn (x,i)
  let z := fn y
  if z != (x,i) || y.1.sum != n || rank y.1 % p s != (r+1) % p s || y.2 ≥ deg s then
    throw (IO.userError "failed round trip")
  IO.println s!"size {n} rank {r}, {repr (x,i)} -> {repr y} -> {repr z} in {(← IO.monoMsNow)-start} ms"
  (← IO.getStdout).flush
def main : IO Unit := do
  trial false 9 0 (by simp [good]) [7,2] 0
  trial true 12 0 (by simp [good]) [9,3] 0
