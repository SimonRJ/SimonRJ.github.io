import Hopkins.TCLog

/-!
# A per-frequency estimate for the trace correction

The lower bound on the active trace permits exponential loss b^k.
After multiplication by the tails this still leaves the fixed geometric
ratio ab². The centered moment error enters linearly.
-/
namespace Hopkins

theorem tc_scalar {a b F r V : ℝ} {k f : ℕ} {p R : ℂ} (ha : 0 ≤ a) (hb : 1 ≤ b)
    (hab : a*b^2 < 1) (hF : 0 ≤ F) (hr : 32 ≤ r) (hV : 0 ≤ V)
    (hf : (f:ℝ) ≤ F*r^2) (hp : ‖p‖ ≤ 8*a^k) (hR : r ≤ 2*b^k*‖R‖)
    (hR' : ‖R-(r:ℂ)‖ ≤ (k:ℝ)^2*b^k*V) :
    ‖p/R‖ ≤ 1/2 ∧
    ‖(f:ℂ)*(Complex.log (1+p/R) - (p/(r:ℂ) - (p/(r:ℂ))^2/2))‖ ≤
      (8192*F/r)*(a*b^2)^k + (32*F*V)*((k:ℝ)^2*(a*b^2)^k) := by
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hr0 : 0 < r := by linarith only [hr]
  have hr' : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hR0 : 0 < ‖R‖ := pos_of_mul_pos_right (hr0.trans_le hR) (by positivity)
  have hRne : R ≠ 0 := norm_pos_iff.mp hR0
  have hab' : a*b ≤ a*b^2 :=
    mul_le_mul_of_nonneg_left (by nlinarith only [hb]) ha
  have ha1 : a ≤ 1 :=
    ((le_mul_of_one_le_right ha hb).trans hab').trans hab.le
  have hzk := pow_le_one₀ (show 0 ≤ a*b^2 by positivity) hab.le (n := k)
  have hx : ‖p/R‖ ≤ 16*(a*b)^k/r := by
    rw [norm_div,div_le_div_iff₀ hR0 hr0,mul_pow]
    calc
      _ ≤ 8*a^k * (2*b^k * ‖R‖) := mul_le_mul hp hR hr0.le (by positivity)
      _ = _ := by ring
  have hx' : ‖p/R‖ ≤ 1/2 := by
    apply hx.trans
    rw [div_le_iff₀ hr0]
    linarith only [hr, (pow_le_pow_left₀ (by positivity) hab' k).trans hzk]
  have hy : ‖p/(r:ℂ)‖ ≤ 1/2 := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hr0.le,div_le_iff₀ hr0]
    linarith only [hr,hp,pow_le_one₀ ha ha1 (n := k)]
  have hcub : ‖p/R‖^3 ≤ 4096*(a*b^2)^k / r^3 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hx 3).trans ?_
    rw [div_pow,mul_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [show (16:ℝ)^3=4096 by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have ha2 : (a*b)^k ≤ 1 := (pow_le_pow_left₀ (by positivity) hab' k).trans hzk
    exact (pow_le_of_le_one (by positivity) ha2 (by decide : 3 ≠ 0)).trans
      (pow_le_pow_left₀ (by positivity) hab' k)
  have herr : ‖p/R - p/(r:ℂ)‖ ≤ 16 * (a*b^2)^k * (k:ℝ)^2 * V / r^2 := by
    rw [show p/R - p/(r:ℂ) = (p/R)*((r:ℂ)-R)/(r:ℂ) by field_simp; ring,
      norm_div,norm_mul,norm_sub_rev,mul_comm ‖p / R‖,Complex.norm_real,Real.norm_of_nonneg hr0.le]
    refine (div_le_div_of_nonneg_right (mul_le_mul hR' hx (norm_nonneg _) (mul_nonneg (by positivity) hV))
      hr0.le).trans_eq ?_
    rw [mul_pow,mul_pow,pow_right_comm b 2 k]
    field_simp
    ring
  refine ⟨hx',?_⟩
  rw [norm_mul,Complex.norm_natCast]
  refine (mul_le_mul hf (tc_log_bound hx' hy) (norm_nonneg _) (by positivity)).trans ?_
  apply (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hcub (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left herr (by norm_num : (0:ℝ) ≤ 2)))
    (by positivity : 0 ≤ F*r^2)).trans_eq
  field_simp
  ring

end Hopkins
