import Contour.ShiftTrace

/-!
# Realizing small shifts on the common-gate chart

All scalar displacements are in turns. The radius bound for a later
label may depend on its own logarithmic depth. The reference below
keeps the original pivot fixed while replacing the outliers.
-/
noncomputable section
variable [Contour.Tilt.Setup]
open Real Finset UnitAddTorus
namespace Contour.Shift
open OPAC038
open Tilt Torus Torus.Deformation Clipped Outlier
variable {N m d n M : ℕ} {R : ℝ} {ks : List ℕ} {i : Fin m}

theorem turn_size : ‖turn‖ = 2*π := by
  rw [turn,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos pi_pos]
  norm_num

variable {F : Fin m → UnitAddCircle → ℂ}

end Contour.Shift
