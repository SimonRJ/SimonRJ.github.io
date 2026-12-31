import Contour.ShiftTrace
import Contour.ShiftWeyl

/-!
# Cancelling the top Weyl factors on the smooth pivot chart

The selected directed factors are a subset of the actual roots and
reverse roots. The residual bound uses a continuous majorant, including
at collisions. It does not assert a small bound relative to core mass.
-/

noncomputable section
variable [Contour.Tilt.Setup]
open Real Finset UnitAddTorus
namespace Contour.Shift
open OPAC038
open Torus Reflection EqualBlock Outlier Clipped

variable {N m M : ℕ}

namespace Disc

theorem nd (N m : ℕ) (t : List ℕ) : (reverseAll 0 (N::t) ++ roots m).Nodup := by
  rw [List.nodup_append]
  refine ⟨Phase.all_nd _ _,roots_nd _,?_⟩
  rintro ⟨i,j⟩ hi hj
  rw [Phase.all_spec] at hi
  rw [roots_spec] at hj
  omega

end Disc

open Disc

end Contour.Shift

