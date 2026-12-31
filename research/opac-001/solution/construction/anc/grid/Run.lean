import GridMain
import Decs

open OPAC OPAC.Grid

private def usage : IO UInt32 := do
  IO.eprintln "Usage  lean --run Run.lean (forward|backward|cycle) (5|7) row1 row2 ..."
  return 2

private def report (p : Nat) (x : Shape) : IO Unit :=
  IO.println s!"{x}    area {x.sum}    rank {rank x}    residue {rankMod p x}"

def main (args : List String) : IO UInt32 := do
  let mode :: modulus :: rows := args | return ← usage
  let some p := modulus.toNat? | return ← usage
  let some x := rows.mapM String.toNat? | return ← usage
  let n := x.sum
  unless decide (IsPart x) && !x.isEmpty do
    IO.eprintln "Give a nonempty list of positive row lengths in weakly decreasing order."
    return 2
  unless (p == 5 && n%5 == 4) || (p == 7 && n%7 == 5) do
    IO.eprintln "Area must be 4 modulo 5 or 5 modulo 7 for the chosen modulus."
    return 2
  match mode with
  | "forward" => report p (forward p n x)
  | "backward" => report p (backward p n x)
  | "cycle" =>
    let mut z := x
    for _ in [:p] do
      report p z
      z := forward p n z
    if z != x then
      IO.eprintln "The return check failed."
      return 1
  | _ => return ← usage
  return 0
