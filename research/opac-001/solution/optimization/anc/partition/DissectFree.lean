import DissectRange
namespace OPAC.Core.Charges.Comp.LP

def tp (p e : Bool) (i : Nat) := if i=0 then p else if e then false else p
def ta (e : Bool) (i : Nat) := if i=0 then true else e
def tt (e : Bool) (i : Nat) (t : Int) := if i=0 then t else if e then t-6 else t+3

def free (e : Bool) (y : Ticket) :=
  if y.1≠0 ∧ e=true then y.1≤2 ∧ y.2.2=[]
  else y.1≤1 ∧ 0<Odd.D y.2.1 ∧ (y.2.2=[] ∨ y.2.2=[1])
instance (e : Bool) (y : Ticket) : Decidable (free e y) := by unfold free;split <;> infer_instance
end OPAC.Core.Charges.Comp.LP
