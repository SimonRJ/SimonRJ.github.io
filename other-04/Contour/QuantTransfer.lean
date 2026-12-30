import Contour.QuantNumerical
import Contour.QuantSavedKernel
import Contour.FittedSolution
import Contour.QuantExteriorIdentity
import Contour.FittedConstruction

/-! The fitted threshold already produces the full fixed-point solution.
Only central and exterior statements for that same solution enter here.
The affine term and the defect are eliminated by the verified identities. -/
noncomputable section
variable [Contour.Tilt.Setup]
open MeasureTheory Finset UnitAddTorus Real Metric
namespace Contour.Torus.Iterated.Fitted.Outside
open OPAC038 OPAC038.Torus OPAC038.Torus.Iterated OPAC038.Torus.Iterated.Fitted OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled FittedReference
variable {a : Sample} {f : ℕ → ℕ}

namespace Saved
open ExteriorProduct
variable {C R : ℝ} (s : Solution a f R) (w : Widths a f R)

theorem modified_norm (p : PreparedColumn a f R) (x : Circles a) :
    let g := s.geometry w
    ‖modified s w x‖ = pref a f * g.Wret x *
      exp ((action s w x).re - (defect a (g.deleted x) (s.pairLogs w x)).re) := by
  intro g
  rw [modified_identity s w x p.safe p.cost,norm_mul,norm_mul,Complex.norm_exp,
    Complex.sub_re,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (pref_pos w),
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (g.retained_nonneg x)]

end Saved
end Contour.Torus.Iterated.Fitted.Outside

