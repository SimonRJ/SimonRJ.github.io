import Contour.CompactDeletion
import CompactSharp

/-!
# Deletion with exponent 3 for at most N particles

The Gaussian coefficient N stays fixed throughout the comparison.
The scalar insertion theorem needs strictly fewer than N old labels,
which holds at every step including the last one.
-/
noncomputable section
variable [Contour.Tilt.Setup]
open MeasureTheory Finset Real
namespace Contour.Compact.Powers
open OPAC038 OPAC038.Compact OPAC038.Compact.Powers
open Ensemble
variable {N d m : ℕ} {D : ℝ}

theorem sharp_coordinate (hd : 1 ≤ D) (dn : d < N) (y : Fin d → ℝ) :
    exp (-3*(N:ℝ)) ≤ ∫ t, (∏ i, (t-y i))^2 ∂gaussian N D := by
  rw [gaussian_integral]
  have cf : Continuous (fun t : ℝ => exp (-(N:ℝ)*t^2/2)*(∏ i, (t-y i))^2) :=
    (gaussian_cont N).mul ((continuous_finset_prod _ (fun _ _ =>
      continuous_id'.sub continuous_const)).pow _)
  apply (Insertion.sharp dn y).trans
  apply setIntegral_mono_set cf.integrableOn_Icc (ae_of_all _ (fun _ => by positivity))
  exact ae_of_all _ (fun _ h => ⟨(neg_le_neg hd).trans h.1,h.2.trans hd⟩)

theorem sharp_deletion (hd : 1 ≤ D) (dn : d < N) :
    exp (-3*(N:ℝ))*Z (gaussian N D) d ≤ Z (gaussian N D) (d+1) :=
  insert_lower (gaussian_support _ _) (sharp_coordinate hd dn)

theorem sharp_deletion_many (hd : 1 ≤ D) (dm : d+m ≤ N) :
    exp (-3*(N:ℝ)*m)*Z (gaussian N D) d ≤ Z (gaussian N D) (d+m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ,mul_add,mul_one,add_comm (_ * _ * (m:ℝ)),exp_add,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (by omega)) (exp_pos _).le).trans
      (sharp_deletion hd (by omega : d+m < N))

theorem sharp_deletion_ratio (pn : 1 ≤ N) (hd : 1 ≤ D) (dm : d+m ≤ N) :
    Z (gaussian N D) d / Z (gaussian N D) (d+m) ≤ exp (3*(N:ℝ)*m) := by
  rw [div_le_iff₀ (gaussian_pos pn hd _),← div_le_iff₀' (exp_pos _),div_eq_inv_mul,← exp_neg,
    ← neg_mul,← neg_mul]
  exact sharp_deletion_many hd dm

end Contour.Compact.Powers
