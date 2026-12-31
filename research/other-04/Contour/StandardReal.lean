import Contour.GapScales

/-! The cutoff bounds read against the real scale. -/
noncomputable section
variable [Contour.Tilt.Setup]
open Real
namespace Contour.Tilt.Sweep
open OPAC038 OPAC038.Tilt
variable {M : ℕ}

/-- The same two bounds with the real scale in place of its integer part. -/
theorem standard_real (h : 2^24 ≤ M) :
    (rt M)^4 ≤ (standard M:ℝ)^5 ∧ (standard M:ℝ)^10 ≤ (rt M)^9 := by
  let y := (rt M)^((17:ℝ)/20)
  have pos : 0 < M := by omega
  have rp := rt_pos pos
  have one : (1:ℝ) ≤ rt M := by exact_mod_cast rt_le (show 1 ≤ M by omega)
  have a : y^20 = (rt M)^17 := by
    unfold y
    rw [← rpow_mul_natCast rp.le,
      show (17:ℝ)/20 * (↑(20:ℕ)) = (↑(17:ℕ):ℝ) by norm_num,rpow_natCast]
  have w : y < (standard M:ℝ)+1 := Nat.lt_floor_add_one y
  have z : 1 ≤ y := one_le_rpow one (by norm_num)
  have b : 1 ≤ (standard M:ℝ) := by
    have j : 0 < standard M := Nat.floor_pos.mpr z
    exact_mod_cast j
  have lo := a.ge.trans (pow_le_pow_left₀ (by unfold y;positivity)
    (by linarith only [w,b] : y ≤ 2*(standard M:ℝ)) 20)
  have big : (2:ℝ)^20 ≤ rt M := by exact_mod_cast rt_le (show 2^20 ≤ M by omega)
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
    rw [← pow_mul,← pow_mul]
    apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2^20)
    rw [mul_pow] at lo
    exact (mul_le_mul_of_nonneg_right big (by positivity)).trans
      ((pow_succ' (rt M) 16).ge.trans lo)
  · have c : (standard M:ℝ)^10 ≤ (M:ℝ)^9 := by exact_mod_cast (standard_range h).2
    exact c.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (rt_low M) 9)

end Contour.Tilt.Sweep
