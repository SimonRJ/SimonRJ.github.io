import Std
namespace Logged
structure Table where
  p : Nat
  k : Nat
  d : Nat
  f : Nat
  g : Nat
  j : Nat
  tree : Nat
def at16 (x i : Nat) := (x >>> (16*i)) % 65536
def one (i : Nat) := 1 <<< i
def next (t : Table) (r : Nat) := (r+1)%t.p
def raw (t : Table) (r : Nat) (b : Bool) (z : Nat) :=
  at16 (if b then t.g else t.f) (r*t.k*t.d+z)
def valid (t : Table) (r : Nat) :=
  (List.range (t.k*t.d)).all fun z =>
    let u := raw t r false z
    u<t.k*t.d && raw t r true u==z
def edge (t : Table) (r z : Nat) := one (z/t.d) ||| one (t.k+raw t r false z/t.d)
def reach (t : Table) (r : Nat) : Nat → Nat
| 0 => 1
| i+1 =>
  let a := reach t r i
  let z := at16 t.tree (r*(2*t.k-1)+i)
  let b := edge t r z
  if z<t.k*t.d && a &&& b != 0 then a ||| b else a
def connected (t : Table) (r : Nat) := reach t r (2*t.k-1)==one (2*t.k)-1

structure Trace where
  out : Nat
  seen : Nat
  ok : Bool
def unite (x y : Trace) : Trace := ⟨y.out,x.seen ||| y.seen,x.ok && y.ok⟩
abbrev Net := Bool → Nat → Trace
def base (t : Table) (r : Nat) : Net := fun b z =>
  let y := raw t r b z
  let i := one ((if b then next t r else r)*t.k+z/t.d)
  let j := one ((if b then r else next t r)*t.k+y/t.d)
  ⟨y,i ||| j,true⟩
def probe (t : Table) (f : Net) (x : Nat) : Nat → Trace
| 0 => ⟨t.k,0,true⟩
| i+1 =>
  let u := f true (x*t.d+(t.d-(i+1)))
  if u.out%t.d=0 then {u with out:=u.out/t.d} else unite u (probe t f x i)
def partner (t : Table) (f : Net) (b : Bool) (x : Nat) : Trace :=
  if b then probe t f x t.d else
  let u := f false (x*t.d)
  let v := probe t f (u.out/t.d) t.d
  unite u {v with out:=if v.out=x then u.out/t.d else t.k}
def skip (t : Table) (f : Net) (b : Bool) : Nat → Nat → Trace
| 0,_ => ⟨0,0,false⟩
| k+1,z =>
  let u := f b z
  let v := partner t f (!b) (u.out/t.d)
  if v.out=t.k then unite v u else
  unite (unite u v) (skip t f b k (v.out*t.d+u.out%t.d))
def level (t : Table) (r : Nat) : Nat → Net
| 0 => base t r
| i+1 => fun b z => skip t (level t r i) b (t.k*t.d+1) z
def query (t : Table) (r : Nat) (b : Bool) (x : Nat) : Nat → Trace × Nat
| 0 => (⟨t.k,0,false⟩,0)
| j+1 =>
  let u := partner t (level t r (6-(j+1))) b x
  if u.out<t.k then (u,6-j) else
  let y := query t r b x j
  (unite u y.1,y.2)
def pop : Nat → Nat → Nat
| 0,x => x
| i+1,x =>
  let y := pop i x
  let s := one i
  let m := (one 512-1)/(one s+1)
  (y &&& m)+((y >>> s) &&& m)
def count (t : Table) (r : Nat) (v : Trace) :=
  if v.ok then pop 9 ((v.seen >>> (r*t.k)) &&& (one t.k-1)) else 65535
def rounds (t : Table) :=
  ((List.range t.k).map fun x =>
    let a := query t 0 false x 6
    if a.1.ok then one (16*(a.2-1)) else one 112).sum
def reflect (t : Table) (r : Nat) (u : Trace) :=
  let y := at16 t.j (r*t.k+u.out)
  unite u ⟨y,one (((t.p-r)%t.p)*t.k+y),y<t.k⟩
def ascend (t : Table) (x : Trace) : Nat → Trace
| 0 => x
| i+1 => let u := ascend t x i;unite u (query t i false u.out 6).1
def descend (t : Table) : Nat → Trace → Trace
| 0,x => x
| i+1,x => descend t i (unite x (query t i true x.out 6).1)
def turn (t : Table) (r x : Nat) :=
  let a := Trace.mk x (one (r*t.k+x)) true
  let b := descend t (min r (t.p-r)) (if 2*r>t.p then reflect t r a else a)
  let c := if 2*r>t.p then reflect t 0 b else b
  let s := next t r
  let d := ascend t (if 2*s>t.p then reflect t 0 c else c) (min s (t.p-s))
  if 2*s>t.p then reflect t (t.p-s) d else d
def sample (t : Table) (r i x : Nat) :=
  if i=2 then count t r (turn t r x)
  else count t (if i=0 then r else next t r) (query t r (decide (i=1)) x 6).1
def summary (t : Table) (r i m : Nat) :=
  ((List.range t.k).map fun x =>
    let v := sample t r i x
    (if v<m then 1 else 0)+(if m<v then 65536 else 0)+
      (if v=t.k then one 32 else 0)+(if v>t.k then one 48 else 0)).sum
end Logged
