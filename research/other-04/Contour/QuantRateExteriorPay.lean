import Contour.QuantRateExteriorTangent

/-! The signed radial first variation, the angular reserve and the
Jacobian are in a single inequality on the changed coordinates. -/
noncomputable section
variable [Contour.Tilt.Setup]
open Real Finset UnitAddTorus
namespace Contour.Torus.Iterated.Fitted.Outside
open OPAC038 OPAC038.Torus OPAC038.Torus.Iterated OPAC038.Torus.Iterated.Fitted OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep WindowLaw Spin Character Reflection EqualBlock
open Stage.ClippedProduct Stage.Volume
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

namespace PreparedColumn
variable (p : PreparedColumn a f R) (s : Solution a f R) (x : Circles a)

def signedCost :=
  p.heightCost s.U x + p.tangentCost s.U x + (p.residualCost s.U x - p.gain s.U x)/2

end PreparedColumn
end Contour.Torus.Iterated.Fitted.Outside
