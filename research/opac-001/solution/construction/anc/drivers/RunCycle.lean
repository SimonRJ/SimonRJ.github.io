import HybridTotal
open OPAC OPAC.Port OPAC.Port.Hybrid.Run

def main (args : List String) : IO Unit := do
  let p::mode::rows := args | throw (IO.userError "Usage: 5|7 next|prev PARTS")
  unless p=="5" || p=="7" do throw (IO.userError "Expected 5 or 7")
  unless mode=="next" || mode=="prev" do throw (IO.userError "Expected next or prev")
  let some x := rows.mapM String.toNat? | throw (IO.userError "Expected natural numbers")
  let s := p=="7"
  let n := x.sum
  letI : Decidable (good s n) := by unfold good;infer_instance
  if h : good s n then
    if IsPart x then
      IO.println (repr (evaluate s n h (mode=="prev") x))
    else throw (IO.userError "Expected weakly decreasing positive parts")
  else throw (IO.userError "Outside the requested progression")
