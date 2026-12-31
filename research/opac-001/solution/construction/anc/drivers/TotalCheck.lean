import HybridTotal
open OPAC OPAC.Port OPAC.Port.Direct OPAC.Port.Hybrid.Run

def check (s : Bool) (n : Nat) (h : good s n) : IO Unit := do
  let F := evaluate s n h false
  let B := evaluate s n h true
  let p := modN s
  for x in parts n do
    let y := F x
    unless B y == x && F (B x) == x && F (conjugate y) == conjugate x &&
      rankMod p y == (rankMod p x + 1)%p && iterate F x p == x do
      throw (IO.userError s!"failed on {x}")
  IO.println s!"PASS n={n}, modulus={p}, {(parts n).length} partitions"
def main : IO Unit := do
  check false 4 (by simp [good])
  check true 5 (by simp [good])
