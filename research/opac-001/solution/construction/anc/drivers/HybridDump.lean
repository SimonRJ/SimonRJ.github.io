import HybridTable
/-! Prints, for every partition of n: the shape, its two transfers between residue classes (from the packed table),
and the hybrid successor and predecessor. hybrid_check.py compares strips.py with this output.
usage: lean --run HybridDump.lean n [part parts]   with n in 4, 5, 9, 14, 19, 24 -/
open OPAC OPAC.Port OPAC.Port.Direct Logged
instance (s : Bool) (n : Nat) : Decidable (good s n) := by unfold good;infer_instance
def flat (x : Shape) : String := " ".intercalate (x.map toString)
def main (l : List String) : IO Unit := do
  let n::m := l.map String.toNat! | throw (IO.userError "usage: n [part parts]")
  let (a,k) := match m with | [a,k] => (a,k) | _ => (0,1)
  let some t := (match n with
    | 4 => some tab4 | 5 => some tab5 | 9 => some tab9 | 14 => some tab14 | 19 => some tab19 | 24 => some tab24
    | _ => none) | throw (IO.userError "No table of that size")
  let s := n==5
  let c := (Array.range (modN s)).map fun r => (cls s n r).toArray
  let move (j : Nat) (x : Shape) : IO Shape := do
    let front := rankMod (modN s) x==j%modN s
    let i := (c[if front then j%modN s else (j+1)%modN s]!).toList.idxOf x
    let q := (query t (j%modN s) (!front) i 6).1
    unless q.ok do throw (IO.userError "fuel")
    return (c[if front then (j+1)%modN s else j%modN s]!)[q.out]!
  if h : good s n then
    let G := tableMove s n h t
    let mut i := 0
    for x in parts n do
      if i%k==a then
        let r := rankMod (modN s) x
        let y ← move r x
        let z ← move (r+modN s-1) x
        let some u := Hybrid.Run.hybridRun s G 100000 false x | throw (IO.userError s!"fuel {x}")
        let some v := Hybrid.Run.hybridRun s G 100000 true x | throw (IO.userError s!"fuel {x}")
        IO.println (";".intercalate ([x,y,z,u,v].map flat))
      i := i+1
  else throw (IO.userError "Size outside progression")
