import Contour.CompactBox

/-!
A uniform estimate on the compact Gaussian reference law, after
conditioning on any measurable region containing the small box and
multiplication by a moderate positive weight.
-/
noncomputable section
variable [Contour.Tilt.Setup]
open MeasureTheory Real
namespace Contour.Compact.Powers
open OPAC038 OPAC038.Compact OPAC038.Compact.Powers

variable {N d : ℕ} {R : ℝ}

def referenceLaw (N d : ℕ) (R : ℝ) := law (gaussian N (3*R)) (d+1)
theorem reference_probability (big : 10^6 ≤ R) (dn : d+1 ≤ N) :
    IsProbabilityMeasure (referenceLaw N d R) :=
  law_probability (gaussian_ne_zero (by omega : 1 ≤ N) (by linarith : 1 ≤ 3*R))
    (by linarith) (gaussian_support _ _) d

theorem box_mass (big : 10^6 ≤ R) (dn : d+1 ≤ N) :
    1 - exp (-(N:ℝ)) ≤ (referenceLaw N d R).real (escaped (d+1) (R/64))ᶜ := by
  haveI := reference_probability big dn
  rw [measureReal_compl (escaped_measurable _ _),measureReal_univ_eq_one]
  exact sub_le_sub_left (escape_probability big dn) _

end Contour.Compact.Powers
