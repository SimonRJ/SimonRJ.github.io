import DissectLocal
namespace OPAC.Core.Charges.Comp.LP

def center (p : Bool) (z : Obj) := -pol p*z.1.b
def near (p : Bool) (z : Obj) :=
  let k := center p z;
  -3≤z.1.a- k ∧ z.1.a- k ≤ 3 ∧ -3≤z.1.c- k ∧ z.1.c- k ≤ 3 ∧ -3≤z.1.e- k ∧ z.1.e- k ≤ 3
instance (p : Bool) (z : Obj) : Decidable (near p z) := by unfold near;dsimp;infer_instance

def farMark (y : Ticket) := y.1=0 ∧ Odd.D y.2.1=1 ∧ 6≤y.2.2.sum
end OPAC.Core.Charges.Comp.LP
