import Hopkins.TCFar

/-!
# The integrated exterior bound and the cost of shrinking the tail

The padded majorant on the exterior controls the full tail integral.
The cost at radius 1/n is bounded by a single exponential with
exponent at most a constant times the rank times log n.
-/
noncomputable section
namespace Hopkins
open Finset MeasureTheory Real

variable {g g' : ℂ → ℂ} {q₁ q₂ u v : ℝ} {a b : ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem tc_far_integral (ha : PeakWitness g q₁ u a) (hb : PeakWitness g' q₂ v b)
    (A : Layout) (L n : ℕ) (hn : 0 < n) (f : ℕ → ℕ) (C : Ω → ℕ → ℝ)
    {Z : Ω → Fin A.H.length → ℂˣ} {J : Ω → ℂ} {G : Set Ω}
    (hL : 3 ≤ L) (hr : 1 ≤ A.H.length) (hrn : A.H.length ≤ n)
    (hf : ∑ k ∈ range n, f (k+1) ≤ n) (hD : tailDegree A.first A.second L ≤ f 1)
    (hG : MeasurableSet G) (hm : CoreMoments μ Z J)
    (hz : ∀ x ∈ Gᶜ, ∀ i, ‖(Z x i:ℂ)⁻¹‖ ≤ 2)
    (hz₁ : ∀ x ∈ Gᶜ, ‖tracePower (Z x) 1‖ ≤ 2*(A.H.length:ℝ))
    (hC : ∀ x ∈ Gᶜ, ∀ k, 1 ≤ k → k ≤ n → 0 < omitOnes f (tailDegree A.first A.second L) k →
      Real.exp (1/2) ≤ C x k)
    (hi : IntegrableOn (fun x => ‖J x‖ * farMajor A L n f (C x) (Z x)) Gᶜ μ) :
    (∫ x in Gᶜ, ‖J x * symPeak ha hb A L n f (Z x)‖ ∂μ) ≤
      farFactor A.H.length n (tailDegree A.first A.second L) *
      ∫ x in Gᶜ, ‖J x‖ * farMajor A L n f (C x) (Z x) ∂μ := by
  rw [← integral_const_mul]
  apply setIntegral_mono_on (sym_extraction ha hb A L n hn f hm).1.norm.integrableOn
    (Integrable.const_mul hi _) hG.compl
  intro x hx
  rw [norm_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (tc_far ha hb A L n hn f (C x) (Z x)
    hL hr hrn hf hD (hz x hx) (hz₁ x hx) (hC x hx)) (norm_nonneg _)

theorem farFactor_bound {r n D : ℕ} {c : ℝ} (hn : 10 ≤ n) (hr : 1 ≤ r)
    (hrn : r ≤ n) (hD : (D:ℝ) ≤ c*r) :
    farFactor r n D ≤ Real.exp ((52+3*c)*r*Real.log n) := by
  have hn' : (10:ℝ) ≤ n := by exact_mod_cast hn
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hrn' : (r:ℝ) ≤ n := by exact_mod_cast hrn
  have hn₀ : 0 < (n:ℝ) := by linarith only [hn']
  have hlog : 1 ≤ Real.log n := by
    have ht := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at ht
    refine le_trans ?_ (Real.log_le_log (by norm_num : 0 < (2:ℝ)^2) (by linarith only [hn']))
    rw [Real.log_pow]
    norm_num
    linarith only [ht]
  have hpow : (n:ℝ)*(2*(r:ℝ)+8) ≤ (n:ℝ)^3 := by
    rw [show (n:ℝ)^3 = (n:ℝ)*(n:ℝ)^2 by ring]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hrn',hn']) hn₀.le
  have ht : (2:ℝ)^28 ≤ Real.exp 28 := by
    have h₂ : 2 ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
    apply (pow_le_pow_left₀ (by norm_num) h₂ 28).trans_eq
    rw [← Real.exp_nat_mul]
    norm_num
  unfold farFactor
  refine (mul_le_mul (mul_le_mul_of_nonneg_left ht (Real.exp_nonneg _))
    (pow_le_pow_left₀ (by positivity) hpow D) (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_add, ← Real.exp_log (pow_pos (pow_pos hn₀ 3) D),Real.log_pow,
    Real.log_pow,← Real.exp_add,Real.exp_le_exp]
  norm_num
  have hrl : 1 ≤ r * Real.log n := one_le_mul_of_one_le_of_one_le hr' hlog
  linarith only [hrl,mul_le_mul_of_nonneg_right hD (zero_le_one.trans hlog)]

end Hopkins
