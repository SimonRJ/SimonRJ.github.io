import Dyson
namespace OPAC.Grid
structure State where
  n : Nat
  b : Nat
  r : Nat
  first : Bool
  deriving DecidableEq, Repr
def dead : State := ⟨1,0,0,false⟩
def root (p n : Nat) (r : Int) : State := ⟨n,n,(r%p).toNat,true⟩
def advance (p : Nat) (s : State) (bit : Bool) : State :=
  if bit then
    if 0<s.b ∧ s.b≤s.n then
      ⟨s.n-s.b,s.b,(((s.r:Int)+1-(if s.first then (s.b:Int) else 0))%p).toNat,false⟩
    else dead
  else if s.n=0 then s else if s.b=0 then dead else ⟨s.n,s.b-1,s.r,s.first⟩
def accept (s : State) := decide (s.n=0 ∧ s.r=0)
def mass (p : Nat) : Nat → State → Nat
| 0,s => if accept s then 1 else 0
| f+1,s => mass p f (advance p s false)+mass p f (advance p s true)
def walk (p : Nat) (s : State) : List Bool → State
| [] => s
| b::w => advance p (walk p s w) b
def cap (p n : Nat) (r : Int) (w : List Bool) :=
  mass p (2*n+1-w.length) (walk p (root p n r) w)
end OPAC.Grid
