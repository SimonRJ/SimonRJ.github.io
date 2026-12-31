import PrefixRoute
namespace OPAC.Route
open OPAC.Fibre
variable {K X Y : Type} {J : Interface K} {A : World X} {n : Nat}
def unshift (x : Y × Idx n) : Y × Idx n :=
  (x.1,⟨if x.2.val=0 then 2*n else x.2.val-1,by have := x.2.property;split <;> omega⟩)
theorem leftShift (x : Y × Idx n) : unshift (shift x)=x := by
  refine Prod.ext rfl ?_
  apply Subtype.ext
  have := x.2.property
  simp only [shift,unshift]
  split <;> split <;> omega
theorem rightShift (x : Y × Idx n) : shift (unshift x)=x := by
  refine Prod.ext rfl ?_
  apply Subtype.ext
  have := x.2.property
  simp only [shift,unshift]
  split <;> split <;> omega
theorem predecessor {B : World (Y × Idx n)} (a : Codec J A) (b : Codec J B)
    (e : Equal a b) (x : X) :
    (step a b unshift (step a b shift x).1).1=x ∧
    (step a b shift (step a b unshift x).1).1=x ∧
    (step a b unshift x).2=2*(a.depth+b.depth) := by
  refine ⟨?_,?_,queries a b e unshift x⟩
  · simp only [step,(correct b a (fun k => (e k).symm) _).1,leftShift,(correct a b e x).1]
  · simp only [step,(correct b a (fun k => (e k).symm) _).1,rightShift,(correct a b e x).1]
#print axioms predecessor
