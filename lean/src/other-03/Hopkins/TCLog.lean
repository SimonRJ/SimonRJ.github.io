import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# The scalar logarithm error in the trace expansion

The principal logarithm has a controlled cubic remainder on the half disk.
Changing the first two Taylor coefficients to the comparison argument adds
a Lipschitz error.
-/

namespace Hopkins

theorem tc_log_bound {x y : ℂ} (hx : ‖x‖ ≤ 1/2) (hy : ‖y‖ ≤ 1/2) :
    ‖Complex.log (1+x) - (y - y^2/2)‖ ≤ 2*‖x‖^3 + 2*‖x-y‖ := by
  have hq : Complex.logTaylor (2+1) x = x - x^2/2 := by
    norm_num [Complex.logTaylor,Finset.sum_range_succ]
    ring
  have hlog := Complex.norm_log_sub_logTaylor_le 2 (hx.trans_lt (by norm_num))
  rw [hq] at hlog
  have hi : (1 - ‖x‖)⁻¹ ≤ 2 :=
    (inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - ‖x‖)).mpr (by linarith)
  have he : ‖Complex.log (1+x) - (x - x^2/2)‖ ≤ 2*‖x‖^3 := by
    apply hlog.trans
    norm_num
    linarith only [mul_le_mul_of_nonneg_left hi (pow_nonneg (norm_nonneg x) 3),
      pow_nonneg (norm_nonneg x) 3]
  have hr : ‖(x - x^2/2) - (y - y^2/2)‖ ≤ 2*‖x-y‖ := by
    rw [show (x - x^2/2) - (y - y^2/2) = (1-(x+y)/2)*(x-y) by ring,norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div, norm_one]
    norm_num
    linarith only [norm_add_le x y,hx,hy]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (x - x^2/2) _).trans (add_le_add he hr)

end Hopkins
