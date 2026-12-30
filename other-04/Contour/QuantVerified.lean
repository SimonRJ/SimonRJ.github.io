import Contour.QuantRaw
import Contour.QuantLogTopBound
import Contour.QuantLogMixed
import Contour.QuantLogLater
import Contour.QuantLogReflect
import Contour.QuantLogIdentity
import Contour.QuantAngularCost
import Contour.QuantFrameWall

/-! Unconditional conclusions for a single fitted row at arbitrarily large
degrees. The same solution on each regular column is used in the central
power series and in the exterior estimate. -/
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

open Spin.Empirical Spin.QuantLog
open scoped ComplexConjugate
variable {R : ℝ}

theorem numerical (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → Numerical a f R := by
  obtain ⟨m,h⟩ := numerical_uniform R hR
  exact ⟨m,fun b hb => h b hb (Bands.sharp_rank b)⟩

end Contour.Torus.Iterated.Fitted.Outside

