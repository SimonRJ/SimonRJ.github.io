import WireIndex
open OPAC OPAC.Port OPAC.Port.Direct Logged
instance (s : Bool) (n : Nat) : Decidable (good s n) := by unfold good;infer_instance
def go (s : Bool) (n : Nat) (t : Table) (a m : Nat) : IO Unit := do
  if a==0 then IO.println s!"size {n} fields {fields s n t} mirrors {mirrors s n t}"
  if h : good s n then
    let mut bad := 0; let mut all := 0; let mut q := 0
    for r in [:t.p] do
      let c := (cls s n r).toArray
      let c' := (cls s n ((r+1)%t.p)).toArray
      let f := signedWire s n h r
      for x in [:c.size] do
        q := q+1
        if q%m==a then
          for i in [:t.d] do
            all := all+1
            let y := f (c[x]!,i)
            let w := raw t r false (x*t.d+i)
            unless w<t.k*t.d && c'[w/t.d]! == y.1 && w%t.d==y.2 && raw t r true w==x*t.d+i do
              bad := bad+1
              if bad<4 then IO.println s!"DISAGREE n={n} r={r} x={c[x]!} i={i} signed={y} stored={c'[w/t.d]!},{w%t.d}"
    IO.println s!"size {n} part {a}/{m} wires {all} disagreements {bad}"
def main (l : List String) : IO Unit := do
  let [n,a,m] := l.map String.toNat! | return
  match n with
  | 4 => go false 4 tab4 a m | 5 => go true 5 tab5 a m | 9 => go false 9 tab9 a m
  | 14 => go false 14 tab14 a m | 19 => go false 19 tab19 a m | 24 => go false 24 tab24 a m | _ => pure ()
