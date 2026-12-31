import Margin
namespace OPAC.Grid

-- Entries along the prefixes of one input, longest prefix first.
def start (a : Weight) : Word → List Nat
| [] => [a []]
| i::u => a (i::u)::start a u

-- Extend one output prefix by a single step j. Only the previous column
-- for this same input and the new boundary count q are needed.
def extend (j : Bool) (q : Nat) : Word → List Nat → List Nat
| [],_ => [q]
| i::u,x::m::z =>
  let t := extend j q u (m::z)
  corner (i==j) m x (t.headD 0)::t
| _,_ => []

def buildWord (b : Weight) (x : Word) : Nat → Word → List Nat → Word
| 0,v,_ => v
| f+1,v,z =>
    let t := extend true (b (true::v)) x z
    if t.headD 0=1 then buildWord b x f (true::v) t
    else buildWord b x f (false::v) (extend false (b (false::v)) x z)

def send (a b : Weight) (d : Nat) (x : Word) :=
  buildWord b x d [] (start a x)
end OPAC.Grid
