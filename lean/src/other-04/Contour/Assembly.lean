import Contour.BlockIntegral
import Contour.StageLocal
import Contour.WeightedChords
import Contour.HighBoth
import FrobeniusPoly
import SignCharacter

/-!
# Application to a cofinal sequence of actual integer rows

The two remaining substantive analytic obligations are kept in the data
below. No coefficient inequality, sign inequality, exceptional set count,
bound for the entire tail or numerical smallness of the phase budget is assumed.
The compact substitution and local estimates are NOT proved by this file.
-/
noncomputable section
variable [Contour.Tilt.Setup]
open MeasureTheory Finset Real UnitAddTorus
namespace Contour.Torus.Iterated.Fitted
open OPAC038 OPAC038.Torus OPAC038.Torus.Iterated OPAC038.Torus.Iterated.Fitted
open Tilt Tilt.Sweep Tilt.Growth Shift WindowLaw Reduction Singletons
open Stage.ClippedProduct
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

abbrev N (a : Sample) := Saddle.startBlock a.M
abbrev tail (a : Sample) := rank a.row - N a
abbrev Domain (a : Sample) := T (N a) × T (tail a)
theorem split_rank (a : Sample) : rank a.row = N a + tail a :=
  (Nat.add_sub_of_le a.front).symm

variable {a : Sample} {f : ℕ → ℕ} {B : ℝ}

variable {i j : ℕ}
def chart (a : Sample) (d : Input i j) (e : rank a.row = i+j) := d.contour e

def rawF (a : Sample) (f : ℕ → ℕ) (d : Input i j) (e : rank a.row = i+j) :=
  Stage.density a.n f a.row a.ks (chart a d e)

open SignCharacter

end Contour.Torus.Iterated.Fitted
