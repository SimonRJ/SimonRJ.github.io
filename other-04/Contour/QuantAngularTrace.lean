import Contour.QuantAngularProduct
import Contour.SparseDensity

/-! Unsquared payment in the original low trace norms, retaining
every physical radial factor and allowing repeated or absent labels. -/
noncomputable section
variable [Contour.Tilt.Setup]
open MeasureTheory Finset UnitAddTorus Real Metric
namespace Contour.Torus.Iterated.Fitted.Outside
open OPAC038 OPAC038.Torus OPAC038.Torus.Iterated OPAC038.Torus.Iterated.Fitted OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled Arc Comparison Chord
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

namespace PreparedColumn
variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)


def savedTrace :=
  ∏ i ∈ range (standard a.M), ‖p.savedSums U x (i+1)‖ ^ Sweep.cycles f (i+1)

theorem savedTrace_pos (reg : Sweep.Regular (index a.u) a.M f) :
    0 < p.savedTrace U x := by
  refine prod_pos ?_
  intro i _
  by_cases hi : i+1 ∈ powers a f
  · exact pow_pos (norm_pos_iff.mpr (physical_trace_ne ⟨i+1,hi⟩ U _
      ((p.safe.widths.geom U).saved_bound x) (p.cost _))) _
  · have hz : Sweep.cycles f (i+1) = 0 := by
      rw [powers_iff reg] at hi
      omega
    rw [hz,pow_zero]
    exact zero_lt_one

theorem radialFactor_pos (reg : Sweep.Regular (index a.u) a.M f)
    (e : Pairs.Edge (WindowLaw.rank a.row)) (he : e ∈ p.selected U x) :
    0 < p.radialFactor U x e :=
  sub_pos.mpr (p.physical_payment_edge U x reg (Bands.sharp_rank a) e (mem_filter.mp he).2.1).1

end PreparedColumn

end Contour.Torus.Iterated.Fitted.Outside
