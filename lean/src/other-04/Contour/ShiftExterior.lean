import Contour.ShiftDepth
import Contour.ShiftDensity
import Contour.ShiftField
import Contour.TailClosure

/-!
The top-outlier set is defined on the actual torus, with the narrow
and wide regions treated together. Each integrand on the right keeps
the true low-frequency residual. No global sign count is inferred.
-/
noncomputable section
variable [Contour.Tilt.Setup]
open MeasureTheory Real Finset UnitAddTorus
namespace Contour.Shift
open OPAC038
open Torus Torus.Chart Torus.Spread Tilt Tilt.Sweep Tilt.Growth Tilt.Layout WindowLaw
open Outlier Clipped
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {M n u r x y : ℕ} {H : ℝ} {f : ℕ → ℕ} {L row ks t : List ℕ}

def exterior {m : ℕ} (hn : Saddle.startBlock M ≤ m) (H : ℝ) :=
  {U : T m | let V := U ∘ Fin.castLE hn
             ¬ (rad V ≤ radius M H/16 ∧ inside (radius M H) V = Finset.univ)}

end Contour.Shift
