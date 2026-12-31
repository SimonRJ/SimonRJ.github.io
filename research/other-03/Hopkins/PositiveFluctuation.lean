import Hopkins.ExponentialMGF

/-!
# A uniform positive fluctuation

Lower and upper exponential moments give a one-sided probability bound.
The constants are deliberately chosen for application to the radial
increments of the random phase at the two real ends of the disk.
-/

noncomputable section
namespace Hopkins
open Filter Topology Real MeasureTheory Set

def fluctuationProb [Palette] : ℝ := edgeStep^2 / (4 * exp 16)

theorem fluctuationProb_pos [Palette] : 0 < fluctuationProb := by
  have := edgeStep_pos
  unfold fluctuationProb
  positivity

/-- Comparing the logarithm with its tangent at 1 both at 1−x/2 and
at (1−x)/(1−x/2)^2 supplies the lower quadratic order. -/
theorem exp_ratio_lower {x : ℝ} (hx : |x| ≤ 1/4) :
    exp (x^2/8) ≤ exp (-x)/(1-x) := by
  obtain ⟨hm,hp⟩ := abs_le.mp hx
  have h1 : 0 < 1-x := by linarith
  have h2 : 0 < 1-x/2 := by linarith
  have h3 := pow_pos h2 2
  have h4 : (1-x/2)^2 ≤ 2 := by nlinarith
  have he : (1-x)/(1-x/2)^2 - 1 ≤ -(x^2/8) := by
    rw [sub_le_iff_le_add, div_le_iff₀ h3]
    nlinarith only [mul_le_mul_of_nonneg_left h4 (sq_nonneg x)]
  have hh := (log_le_sub_one_of_pos (div_pos h1 h3)).trans he
  rw [Real.log_div h1.ne' h3.ne', Real.log_pow] at hh
  push_cast at hh
  rw [← Real.le_log_iff_exp_le (div_pos (exp_pos _) h1),
    Real.log_div (exp_pos _).ne' h1.ne', Real.log_exp]
  linarith only [hh,log_le_sub_one_of_pos h2]

theorem base_mgf_lower (s : Finset ℕ) (a : ℕ → ℝ)
    (ha : ∀ k ∈ s, |a k| ≤ 1/4) :
    exp ((∑ k ∈ s, (a k)^2) / 8) ≤
    ∫ ω, exp (∑ k ∈ s, a k * (baseX ω k - 1)) ∂model := by
  have hx (k : ℕ) (hk : k ∈ s) : 1*a k < 1 := by
    have h := (le_abs_self _).trans (ha k hk)
    linarith
  have he := base_mgf_exact s a 1 hx
  simp only [one_mul] at he
  rw [he,Finset.sum_div,Real.exp_sum]
  exact Finset.prod_le_prod (fun i _ => (exp_pos _).le)
    (fun i hi => exp_ratio_lower (ha i hi))

theorem weighted_mgf_lower [Palette] (s : Finset ℕ) (a : ℕ → ℝ)
    (ha : ∀ k ∈ s, |a k| ≤ 1/4) :
    exp ((∑ k ∈ s, (a k)^2) / pal / 8) ≤
    ∫ ω, exp (∑ k ∈ s, a k * (exponentialX ω k - 1)) ∂model := by
  simp_rw [flatX_weighted]
  rw [← flatX_square]
  exact base_mgf_lower _ _ fun j hj => spreadW_abs (by norm_num) ha hj

private theorem exponential_gap {a : ℝ} (ha : 0 < a) : exp a + a ≤ exp (2*a) := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp a) (exp_pos a).le
  have h' := mul_le_mul_of_nonneg_left (one_le_exp ha.le) ha.le
  rw [two_mul,exp_add]
  nlinarith only [h,h']

private theorem fluctuation_of_moments [Palette] {Y : (ℕ → ℝ) → ℝ} (hy : Measurable Y)
    (hi : Integrable (fun ω => exp (Y ω)) model)
    (hi' : Integrable (fun ω => exp (2*Y ω)) model)
    (hl : exp (2*edgeStep) ≤ ∫ ω, exp (Y ω) ∂model)
    (hu : (∫ ω, exp (2*Y ω) ∂model) ≤ exp 16) :
    fluctuationProb ≤ model.real {ω | edgeStep < Y ω} := by
  let S := {ω | edgeStep < Y ω}
  have es := edgeStep_pos
  let M := 2/edgeStep * exp 16
  have hM : 0 < M := by unfold M; positivity
  have hS : MeasurableSet S := measurableSet_lt measurable_const hy
  have hconst := integrable_const (μ := model) (exp (edgeStep))
  have hfirst := hi'.div_const M
  have hsecond := (integrable_const (μ := model) M).indicator hS
  have hsum : Integrable (fun ω => exp (edgeStep) + exp (2*Y ω) / M) model := hconst.add hfirst
  have h : (∫ ω, exp (Y ω) ∂model) ≤
      ∫ ω, exp (edgeStep) + exp (2*Y ω) / M + S.indicator (fun _ => M) ω ∂model := by
    apply integral_mono hi (hsum.add hsecond)
    intro ω
    simp only [Pi.add_apply]
    by_cases hs : ω ∈ S
    · rw [Set.indicator_of_mem hs]
      rw [two_mul,exp_add]
      have hp : exp (Y ω) ≤ exp (Y ω) * exp (Y ω) / M + M := by
        rw [← sub_le_iff_le_add,le_div_iff₀ hM]
        nlinarith only [sq_nonneg (exp (Y ω)-M), mul_pos (exp_pos (Y ω)) hM]
      linarith only [hp,exp_pos (edgeStep)]
    · rw [Set.indicator_of_not_mem hs,add_zero]
      exact (exp_le_exp.mpr (not_lt.mp hs)).trans (le_add_of_nonneg_right (by positivity))
  rw [integral_add hsum hsecond,integral_add hconst hfirst,
    integral_const,measureReal_univ_eq_one,one_smul,integral_div,
    integral_indicator hS,setIntegral_const,smul_eq_mul] at h
  have hm : (∫ ω, exp (2*Y ω) ∂model)/M ≤ edgeStep/2 := by
    rw [div_le_iff₀ hM]
    exact hu.trans_eq (by unfold M; field_simp; ring)
  have hc : edgeStep/2 ≤ model.real S * M := by linarith only [h,hm,hl,exponential_gap es]
  have he : fluctuationProb = (edgeStep/2)/M := by
    unfold fluctuationProb M
    have hn := (exp_pos (16:ℝ)).ne'
    field_simp
    ring
  rw [he,div_le_iff₀ hM]
  exact hc

theorem positive_fluctuation [Palette] (s : Finset ℕ) (a : ℕ → ℝ)
    (ha : ∀ k ∈ s, |a k| ≤ 1/4)
    (hl : 1/128 ≤ ∑ k ∈ s, (a k)^2) (hu : (∑ k ∈ s, (a k)^2) ≤ 4) :
    fluctuationProb ≤ model.real {ω | edgeStep < ∑ k ∈ s, a k * (exponentialX ω k - 1)} := by
  have h₁ (k : ℕ) (hk : k ∈ s) : |1 * a k| ≤ 1/2 := by
    rw [one_mul]
    exact (ha k hk).trans (by norm_num)
  have h₂ (k : ℕ) (hk : k ∈ s) : |2 * a k| ≤ 1/2 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [ha k hk]
  have hi := (weighted_mgf s a 1 h₁).1
  simp only [one_mul] at hi
  obtain ⟨hi',hm⟩ := weighted_mgf s a 2 h₂
  refine fluctuation_of_moments ?_ hi hi' ?_ ?_
  · exact Finset.measurable_sum s fun k _ =>
      ((measurable_exponentialX k).sub_const 1).const_mul _
  · refine (exp_le_exp.mpr ?_).trans (weighted_mgf_lower s a ha)
    have p := pal_real
    rw [div_div,le_div_iff₀ (by positivity),edgeStep]
    refine le_trans (le_of_eq ?_) hl
    field_simp
    ring
  · apply hm.trans
    rw [exp_le_exp]
    simp_rw [mul_pow]
    rw [← Finset.mul_sum]
    linarith only [hu]

end Hopkins
