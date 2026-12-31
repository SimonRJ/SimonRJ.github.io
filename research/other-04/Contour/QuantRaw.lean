import Contour.QuantPaid
import Contour.QuantFrameProduct
import Contour.QuantFrameFar
import Contour.QuantSevereEnergy
import Contour.QuantBandSaving
import Contour.QuantAngularSparse

/-! The remaining exterior estimate contains no product of trace powers.
It uses the non-trace factors of the true chart on one side, the modified
ones on the other, and the signed sparse correction. Keep the weights
multiplicative even at collisions. -/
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

open ExteriorProduct
variable {R : ℝ}
namespace PreparedColumn
variable (p : PreparedColumn a f R) (s : Solution a f R) (x : Circles a)

def savedFactors : ℝ :=
  (∏ i : Fin (N a), ‖(p.referenceTop s.U x i ^ a.x)⁻¹‖) *
  (∏ e ∈ p.selected s.U x, p.radialFactor s.U x e)

theorem savedFactors_eq :
    p.bandReference s.U x = p.savedFactors s x * ‖powerTerm s p.safe.widths x‖ := by
  rw [bandReference,mul_comm (∏ e ∈ _, _),← mul_assoc,p.reference_product s x,savedFactors]
  ring

def adjustedFactors : ℝ :=
  p.outside s.U x * exp ((p.residualCost s.U x - p.gain s.U x)/2) * p.savedFactors s x

def modifiedFactors : ℝ :=
  let w := p.safe.widths
  ‖heightTerm s w x‖ * ‖crossTerm s w x‖ * ‖wallJac s w x‖

theorem modifiedFactors_eq :
    ‖modified s p.safe.widths x‖ = p.modifiedFactors s x * ‖powerTerm s p.safe.widths x‖ := by
  simp only [modified,modifiedFactors,norm_mul]
  ring

end PreparedColumn

end Contour.Torus.Iterated.Fitted.Outside

