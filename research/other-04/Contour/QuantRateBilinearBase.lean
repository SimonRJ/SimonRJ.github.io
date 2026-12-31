import Contour.QuantRateMask
import Contour.QuantRateBilinearCore

/- One symmetric logarithmic kernel for each pair of blocks. The
baseline takes the full wall at each block and each cross pair once. -/
noncomputable section
variable [Contour.Tilt.Setup]
open MeasureTheory Finset
namespace Contour.Torus.Iterated.Fitted.Spin.QuantLog
open OPAC038 OPAC038.Torus OPAC038.Torus.Iterated OPAC038.Torus.Iterated.Fitted
open Shift Empirical QuantSeries Outside Outside.FittedReference

variable {a : Sample} {R : ℝ}

def B (f : ℕ → ℕ) (U : Fields a R) (i j : Index a) :=
  if i = j then logDisk f U i else rawInteraction f U i j

def pairBase (f : ℕ → ℕ) (U : Fields a R) : ℂ :=
  ∑ i, ∑ j, if i ≤ j then
    (a.fittedPlan.ks.get i:ℂ)*(a.fittedPlan.ks.get j:ℂ)*
      (∫ u, ∫ v, B f U i j (u,v) ∂laws a R j ∂laws a R i) else 0

end Contour.Torus.Iterated.Fitted.Spin.QuantLog
