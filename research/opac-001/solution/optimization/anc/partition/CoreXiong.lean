import CoreBundle
import DissectSmall

/-! The nine-factor bound and its action on ordinary partitions.
The finite and unbounded local injections have disjoint images. -/
namespace OPAC.Core
namespace Charges
open Comp.LP

def boundedRepair : SmallRepair := ⟨small,small_spec,small_inj⟩

theorem compensation : Compensated := combined boundedRepair

/-- For each BG-rank and crank, the signed quotient by [5] of the
inventory with one unrestricted quotient component is nonnegative. -/
theorem xiong {n : Nat} (h : n%5=4) (j i : Int) : 0≤quotient n j i :=
  positive regular compensation h j i

theorem allSizes : LatticePositivity := latticeProof boundedRepair

#print axioms xiong
#print axioms allSizes
end Charges

namespace Frozen
/-- The coefficient form for an arbitrary subset of the ten runners. -/
theorem sharpCoefficient (m : Mask) : Positive m ↔ number m≤9 :=
  coefficient_boundary Charges.allSizes m

/-- Global replacement-equivariant cycles on individual partitions. -/
theorem sharpAction (m : Mask) : (∃ row,Action m row) ↔ number m≤9 :=
  Charges.boundary Charges.allSizes m

theorem cyclePermutation (m : Mask) (a : number m≤9) :
    ∃ f : Shape → Shape, ∃ iter : Nat → Shape → Shape,
    (∀ x, iter 0 x=x) ∧ (∀ n x, iter (n+1) x=f (iter n x)) ∧
    ∀ x, Admissible x →
      Admissible (f x) ∧ (f x).sum=x.sum ∧ saved m (encode (f x)).1=saved m (encode x).1 ∧
      bg (f x)=bg x ∧ (crank (f x)=crank x+1 ∨ crank (f x)=crank x-4) ∧
      (∀ n, iter n x=x ↔ n%5=0) ∧
      (∀ r, ValidQ r → f (replace m r x)=replace m r (f x)) := by
  obtain ⟨row,h⟩ := (sharpAction m).mpr a
  refine ⟨turn row,turns row,fun _ => rfl,fun _ _ => rfl,?_⟩
  intro x g
  obtain ⟨p,q,r,s,t⟩ := turn_spec h g
  exact ⟨p,q,r,s,t,exact_period h g,fun _ v => turn_commutes h g v⟩

#print axioms sharpCoefficient
#print axioms sharpAction
#print axioms cyclePermutation
end Frozen
end OPAC.Core
