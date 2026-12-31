import Hopkins.LagrangeSum
import Mathlib.Analysis.SpecificLimits.Basic

/-! At the selected interpolation depth the normalized error is dominated
by two geometric sequences with ratios strictly below one. -/
namespace Hopkins
open Filter Topology

theorem lagrange_small {K C : ℝ} (hK : 0 < K) (hC : 0 < C) :
    ∀ᶠ j : ℕ in atTop, let M := ((2:ℕ)^j:ℝ)
                        let e := 2*K*(1/2048:ℝ)^(2*j)
                        e + (C*(1/M^20) + e)*12^(2*j) ≤ (1/M^12)/2 := by
  let A : ℝ := (1/2048)^2 * 12^2 * 2^12
  let B : ℝ := 12^2 / 2^8
  have ha : Tendsto (fun j : ℕ => 4*K*A^j) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ A by norm_num [A])
      (show A < 1 by norm_num [A])).const_mul (4*K)
  have hb : Tendsto (fun j : ℕ => |C| * B^j) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ B by norm_num [B])
      (show B < 1 by norm_num [B])).const_mul |C|
  rw [abs_of_pos hC] at hb
  filter_upwards [(ha.add hb).eventually_lt_const (show (0:ℝ)+0 < 1/2 by norm_num)] with j hj
  let M := ((2:ℕ)^j:ℝ)
  let e := 2*K*(1/2048:ℝ)^(2*j)
  have hm : M = (2:ℝ)^j := by simp [M]
  have hp : 0 < M := by rw [hm]; positivity
  have he : 0 ≤ e := by unfold e; positivity
  have he' : e ≤ e * 12^(2*j) :=
    le_mul_of_one_le_right he (one_le_pow₀ (by norm_num))
  have hu : 4*K*A^j = 2*e*12^(2*j)*M^12 := by
    unfold A e
    rw [hm, mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul, Nat.mul_comm j 12]
    ring
  have hv : C*B^j = C*(1/M^20)*12^(2*j)*M^12 := by
    have hb' : B^j = (12:ℝ)^(2*j) / M^8 := by
      unfold B
      rw [hm,div_pow,← pow_mul,← pow_mul,← pow_mul,Nat.mul_comm j 8]
    rw [hb']
    field_simp [hp,hC]
    ring
  rw [hu,hv] at hj
  change e + (C*(1/M^20) + e)*12^(2*j) ≤ (1/M^12)/2
  rw [div_right_comm,le_div_iff₀ (by positivity : 0 < M^12)]
  linarith only [hj,mul_le_mul_of_nonneg_right he' (pow_nonneg hp.le 12)]

end Hopkins
