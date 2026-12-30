import Contour.FittedConstruction

/- An arbitrary positive tolerance for the actual normalized traces. -/
noncomputable section
variable [Contour.Tilt.Setup]
open MeasureTheory Finset UnitAddTorus Real Metric
namespace Contour.Torus.Iterated.Fitted.Outside
open OPAC038 OPAC038.Torus OPAC038.Torus.Iterated OPAC038.Torus.Iterated.Fitted OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled FittedReference

theorem trace_close {R ε : ℝ} (hR : 1 ≤ R) (he : 0 < ε) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → Cap (WindowLaw.rank a.row) a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
      ∀ (u : Index a → Disk R), ‖u‖ ≤ 1/8 → ∀ p,
        ‖(fittedSource a f).P (laws a R) u p - 1‖ ≤ ε := by
  obtain ⟨m,h⟩ := trace_cost_small hR he
  refine ⟨m,?_⟩
  intro a ha bd f hf reg u bu p
  letI : ∀ i, IsProbabilityMeasure (laws a R i) := prob a hR
  exact ((fittedSource a f).trace_bound (laws a R) (support a hR) u bu p).trans (h a ha bd f hf reg p)

end Contour.Torus.Iterated.Fitted.Outside

