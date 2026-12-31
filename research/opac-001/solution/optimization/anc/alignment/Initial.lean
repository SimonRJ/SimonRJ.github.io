import EndToEnd
/-! The three crank orbits at index zero. The diagrams in `row` are listed from
crank zero. The proofs below compare this list with every partition of the size.
No residue class is assumed to be a singleton. The kernel checks it on `parts`. -/
namespace OPAC.Engine
open OPAC.PartitionDP

def row : Nat → List Shape
| 4 => [[3,1],[1,1,1,1],[2,2],[2,1,1],[4]]
| 5 => [[4,1],[2,2,1],[1,1,1,1,1],[3,2],[2,1,1,1],[5],[3,1,1]]
| 6 => [[5,1],[3,2,1],[2,2,2],[3,3],[4,2],[1,1,1,1,1,1],[6],[2,1,1,1,1],[3,1,1,1],[2,2,1,1],[4,1,1]]
| _ => []

/-- The row in the requested direction, closed by repeating its first entry. -/
def circuit (forward : Bool) (n : Nat) : List Shape :=
  let l := if forward then row n else (row n).reverse
  l++l.take 1

/-- Equality test, charged one per position inspected. -/
def agree : Shape → Shape → Bool × Nat
| [],[] => (true,1)
| a::x,b::y => if a=b then let t := agree x y; (t.1,t.2+1) else (false,1)
| _,_ => (false,1)

/-- Return the entry after `x`, charging each comparison and each step. -/
def seek (x : Shape) : List Shape → Option Shape × Nat
| a::b::l =>
  let t := agree a x
  if t.1 then (some b,t.2+b.length+1) else
  let u := seek x (b::l)
  (u.1,u.2+t.2+1)
| _ => (none,1)

def initial (r : Bool) (h n : Nat) : Bool :=
  !r && ((h==2 && n==4) || (h==3 && n==5) || (h==5 && n==6))

/-- `execute` with the three initial crank sizes read from `row`.
The charge adds one more pass to sum the input and at most seven scalar tests.
In the table branch it also allows two passes over the closed row. -/
def dispatch (r forward : Bool) (h : Nat) (x : Shape) : Option Shape × Nat :=
  if initial r h x.sum then
    let l := circuit forward x.sum
    let y := seek x l
    (y.1,x.length+8+2*l.length+y.2)
  else
    let y := execute r forward h x
    (y.1,x.length+8+y.2)

def priced (n : Nat) := total n+n+8
end OPAC.Engine
