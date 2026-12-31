import CoreMissing
import DissectComp
namespace OPAC.Core.Charges.Comp.LP

abbrev Obj := Five × Shape
def pol (p : Bool) : Int := if p then 1 else -1
def bg (p a : Bool) (z : Five) : Int :=
  (1-(2*pol p+2*pol a+1))/4 + pol p*(z.b+z.d)+pol a*(z.a+z.e)+z.c
def wt (z : Obj) : Int := z.1.energy+2*z.2.sum
def ValidObj (p a : Bool) (j t : Int) (z : Obj) :=
  IsPart z.2 ∧ bg p a z.1=j ∧ wt z=t

/-- p selects A (true) or A' (false). e selects the double E compensation. -/
abbrev Ticket := Nat × Obj
def deficit (z : Obj) := Odd.D z.1= -1 ∧ z.2=[]
def unused (p e : Bool) (j t : Int) (y : Ticket) :=
  if y.1=0 then
    ValidObj p true j t y.2 ∧
    (∀ x : Obj, IsPart x.2 → ¬ deficit x → Odd.step false x.1 x.2≠y.2)
  else if e then
    y.1≤2 ∧ ValidObj false true j (t-6) y.2 ∧ 1∉y.2.2
  else
    y.1=1 ∧ ValidObj p false j (t+3) y.2 ∧
    Odd.missing (Odd.D y.2.1) (Odd.W true y.2.1) y.2.2

structure Repair where
  defect : Bool → Bool → Obj → Ticket
  spec : ∀ (p e : Bool), (e=true → p=false) → ∀ (z : Obj), deficit z →
    unused p e (bg (!p) true z.1) (wt z+1) (defect p e z)
  inj : ∀ (p e : Bool), (e=true → p=false) → ∀ (x y : Obj), deficit x → deficit y →
    defect p e x=defect p e y → x=y
end OPAC.Core.Charges.Comp.LP
