import Contour.FittedPowers

/-!
# The first height of a fitted row and its degree correction

The adjusted second block enters through the bound Shift.row_tail.
The denominator in the unrounded saddle height contains the full
first multiplicity. Its cancellation against the rank scale gives
a strict power saving in M before any frequency is chosen.
-/
noncomputable section
variable [Contour.Tilt.Setup]
open Real Finset
namespace Contour.Torus.Iterated.Fitted.Outside
open OPAC038 OPAC038.Torus OPAC038.Torus.Iterated OPAC038.Torus.Iterated.Fitted OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep Tilt.Growth Tilt.Layout WindowLaw

theorem fitted_height_top (a : Sample) (f : ℕ → ℕ) :
    (fittedSource a f).height (first a) = a.x := by
  have np : 0 < 2^a.fittedPlan.k := by positivity
  change a.row[0]?.getD 0 = a.x
  rw [Sample.row, Plan.row, Fit.shape,List.append_assoc,
    List.getElem?_append_left (by simpa only [List.length_replicate] using np),
    List.getElem?_replicate,if_pos np]
  rfl

end Contour.Torus.Iterated.Fitted.Outside

