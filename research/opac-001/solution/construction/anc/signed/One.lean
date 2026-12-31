import DirectMain
open OPAC OPAC.Port OPAC.Port.Direct
def query (s : Bool) (x : Shape) (mode : String) : IO Unit := do
  let n := x.sum
  letI : Decidable (good s n) := by unfold good;infer_instance
  if h : good s n then
    if IsPart x then do
      let r := rank x % p s
      let f := action s n h
      let y ← match mode with
        | "next" => pure (f x)
        | "prev" => pure (iterate f x (modN s - 1))
        | "adj" => pure ((raw s n h r).run x)
        | "back" => pure ((raw s n h (r-1)).run x)
        | _ => throw (IO.userError "Use next, prev, adj or back")
      IO.println (repr y)
    else throw (IO.userError "Expected positive parts in decreasing or equal order")
  else throw (IO.userError "Size outside progression")
def main (args : List String) : IO Unit := do
  let m::mode::rows := args | throw (IO.userError "Usage: one 5|7 next|prev|adj|back PARTS")
  let some x := rows.mapM String.toNat? | throw (IO.userError "Expected integers")
  if m != "5" && m != "7" then throw (IO.userError "Expected 5 or 7")
  query (m=="7") x mode
