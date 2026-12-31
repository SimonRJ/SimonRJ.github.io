import Contour.QuantRatePaddedTopTransfer
import Contour.QuantRatePaddedCoeff

/-! Uniform bound on the corrected top kernel for every padded list. -/
noncomputable section
variable [Contour.Tilt.Setup]
open MeasureTheory Finset UnitAddTorus Real Metric
namespace Contour.Torus.Iterated.Fitted.Outside.PaddedLog
open OPAC038 OPAC038.Torus OPAC038.Torus.Iterated OPAC038.Torus.Iterated.Fitted OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled FittedReference
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

theorem topKernel_uniform (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → Cap (WindowLaw.rank a.row) a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
      ∀ (w : Widths a f R) (s : Solution a f R) (x : Circles a), ∀ z ∈ QuantSeries.disk (4*R),
        ‖topKernel w s.U x z‖ ≤ C * step a.M^2 :=
  topKernel_from_high R hR (diagCoeff_high R hR)

end Contour.Torus.Iterated.Fitted.Outside.PaddedLog

