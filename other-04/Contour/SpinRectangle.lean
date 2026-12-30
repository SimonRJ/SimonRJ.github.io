import Contour.SpinKernelPair

/-! Reflection at the top block and summation of the mixed rectangular
    differences. The coefficient bounds and analytic identities entering
    these steps are hypotheses. -/
noncomputable section
variable [Contour.Tilt.Setup]
open Finset
open scoped ComplexConjugate
namespace Contour.Torus.Iterated.Fitted.Spin
open OPAC038 OPAC038.Torus OPAC038.Torus.Iterated OPAC038.Torus.Iterated.Fitted
namespace Rectangle

/-- For the affine first variation only its values at 1 and -1 are needed. -/
theorem reflection {a β : ℂ} (h : a - β = conj (a + β)) :
    a.im = 0 ∧ β.re = 0 := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.add_re,
    Complex.sub_im,Complex.add_im] at hr hi
  constructor <;> linarith

variable {ι : Type*} [Fintype ι]

end Rectangle
end Contour.Torus.Iterated.Fitted.Spin

