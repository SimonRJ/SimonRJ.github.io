import Hopkins.Resample
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals

/-!
# Finite exponential moments for the limiting model

The one-coordinate integral is an elementary power integral on (0,1].
Replacing one input with a fresh uniform value factors the finite product.
The quadratic estimate applies for every scalar x ≤ 1/2.
-/

namespace Hopkins
open Filter Topology Real MeasureTheory Set

/-- Product integral for finitely many independent coordinates. -/
theorem model_integral_prod (s : Finset ℕ) (f : ℕ → ℝ → ℝ) (hf : ∀ k, Measurable (f k)) :
    (∫ ω, ∏ k ∈ s, f k (ω k) ∂model) = ∏ k ∈ s, ∫ u, f k u ∂uniform01 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    let H := fun (ω : ℕ → ℝ) => ∏ i ∈ insert k s, f i (ω i)
    let J := fun (ω : ℕ → ℝ) => ∏ i ∈ s, f i (ω i)
    have mh : Measurable H :=
      Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
    have he (p : (ℕ → ℝ) × ℝ) : H (resample k p) = J p.1 * f k p.2 := by
      unfold H J resample
      rw [Finset.prod_insert hk,Function.update_self,mul_comm]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      rw [Function.update_of_ne (show i ≠ k from fun h => hk (h ▸ hi))]
    change (∫ ω, H ω ∂model) = _
    rw [← resample_map k,integral_map (measurable_resample k).aemeasurable
      mh.aestronglyMeasurable]
    simp_rw [he]
    rw [integral_prod_mul, Finset.prod_insert hk, ← ih, mul_comm]

theorem exp_ratio_quadratic {x : ℝ} (hx : x ≤ 1/2) :
    exp (-x) / (1-x) ≤ exp (x^2) := by
  have hp : 0 < 1-x := by linarith
  have hl : 1 ≤ exp (x^2+x) * (1-x) := by
    rcases le_total x 0 with hn|hn
    · apply le_trans _ (mul_le_mul_of_nonneg_right (add_one_le_exp (x^2+x)) hp.le)
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) hn]
    · apply le_trans _ (mul_le_mul_of_nonneg_right
        (quadratic_le_exp_of_nonneg (add_nonneg (sq_nonneg x) hn)) hp.le)
      have h₁ : 0 ≤ 1-x-x^2 := by nlinarith
      have h₂ : 2*x ≤ (1+x)^2*(1-x) := by nlinarith [mul_nonneg hn h₁]
      nlinarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg x)]
  rw [div_le_iff₀ hp]
  apply le_of_mul_le_mul_right _ (exp_pos x)
  rw [← exp_add, neg_add_cancel, exp_zero, mul_right_comm, ← exp_add]
  exact hl

theorem expQuantile_mgf {x : ℝ} (hx : x < 1) :
    (∫ u, exp (x * (expQuantile u - 1)) ∂uniform01) = exp (-x) / (1-x) := by
  have he : (fun u => exp (x * (expQuantile u - 1))) =ᵐ[uniform01]
      (fun u : ℝ => exp (-x) * u^(-x)) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with u hu
    change 0 < u ∧ u ≤ 1 at hu
    rw [expQuantile, if_pos hu, Real.rpow_def_of_pos hu.1, ← exp_add]
    congr 1
    ring
  rw [integral_congr_ae he, integral_const_mul, uniform01,
    ← intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1),
    integral_rpow (Or.inl (show -1 < -x by linarith)), Real.one_rpow,
    Real.zero_rpow (by linarith : -x+1 ≠ 0), sub_zero, neg_add_eq_sub]
  ring

theorem weighted_mgf_exact (s : Finset ℕ) (a : ℕ → ℝ) (t : ℝ)
    (h : ∀ k ∈ s, t * a k < 1) :
    (∫ ω, exp (t * ∑ k ∈ s, a k * (exponentialX ω k - 1)) ∂model) =
      ∏ k ∈ s, exp (-(t*a k)) / (1-t*a k) := by
  let f (k : ℕ) (u : ℝ) := exp ((t * a k) * (expQuantile u - 1))
  have hf (k : ℕ) : Measurable (f k) :=
    ((measurable_expQuantile.sub_const 1).const_mul _).exp
  have he (ω : ℕ → ℝ) : exp (t * ∑ k ∈ s, a k * (exponentialX ω k - 1)) =
      ∏ k ∈ s, f k (ω k) := by
    simp only [Finset.mul_sum, Real.exp_sum, f, exponentialX, mul_assoc]
  simp_rw [he]
  rw [model_integral_prod s f hf]
  exact Finset.prod_congr rfl fun k hk => expQuantile_mgf (h k hk)

theorem weighted_mgf (s : Finset ℕ) (a : ℕ → ℝ) (t : ℝ)
    (h : ∀ k ∈ s, |t * a k| ≤ 1/2) :
    Integrable (fun ω => exp (t * ∑ k ∈ s, a k * (exponentialX ω k - 1))) model ∧
      (∫ ω, exp (t * ∑ k ∈ s, a k * (exponentialX ω k - 1)) ∂model) ≤
        exp (∑ k ∈ s, (t*a k)^2) := by
  have hu (k : ℕ) (hk : k ∈ s) : t * a k ≤ 1/2 := (le_abs_self _).trans (h k hk)
  have hl (k : ℕ) (hk : k ∈ s) : t * a k < 1 := (hu k hk).trans_lt (by norm_num)
  have hp (k : ℕ) (hk : k ∈ s) : 0 < exp (-(t*a k)) / (1-t*a k) :=
    div_pos (exp_pos _) (sub_pos.mpr (hl k hk))
  constructor
  · apply Integrable.of_integral_ne_zero
    rw [weighted_mgf_exact s a t hl]
    exact (Finset.prod_pos hp).ne'
  · rw [weighted_mgf_exact s a t hl, Real.exp_sum]
    exact Finset.prod_le_prod (fun k hk => (hp k hk).le)
      (fun k hk => exp_ratio_quadratic (hu k hk))

end Hopkins
