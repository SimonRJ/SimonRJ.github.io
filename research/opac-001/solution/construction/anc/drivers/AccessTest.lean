import TraceMap
import AccessData
open Logged
def main (l : List String) : IO Unit := do
  let [n,i,r] := l.map String.toNat! | return
  let some (t,d) := (match n with
    | 4 => [(tab4,log4_0),(tab4,log4_1),(tab4,log4_2)] | 5 => [(tab5,log5_0),(tab5,log5_1),(tab5,log5_2)]
    | 9 => [(tab9,log9_0),(tab9,log9_1),(tab9,log9_2)] | 14 => [(tab14,log14_0),(tab14,log14_1),(tab14,log14_2)]
    | 19 => [(tab19,log19_0),(tab19,log19_1),(tab19,log19_2)] | 24 => [(tab24,log24_0),(tab24,log24_1),(tab24,log24_2)]
    | _ => [])[i]? | return
  let bad := (List.range t.k).filter fun x => sample t r i x != at16 d (r*t.k+x)
  IO.println s!"size {n} log {i} side {r} entries {t.k} disagreements {bad.length}"
