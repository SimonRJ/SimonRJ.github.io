import Hopkins.ExponentialCF

/-!
# A finite Fourier bound for simultaneous small values

If the characteristic functions of the pairwise differences are small,
the mean squared modulus of the sum of the corresponding phases is small.
On the event that all arguments lie between −1 and 1 each phase has real
part at least one half. No joint density or Fourier inversion is needed.
-/

namespace Hopkins
open Set Filter MeasureTheory Complex
open scoped ComplexConjugate

theorem phaseFactor_re_lower {x : ℝ} (hx : |x| ≤ 1) :
    1/2 ≤ (phaseFactor x).re := by
  rw [phaseFactor, Complex.exp_ofReal_mul_I_re]
  have ht : |x/2| ≤ 1/2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact div_le_div_of_nonneg_right hx (by norm_num)
  have hs := (abs_le.mp (Real.cos_bound (ht.trans (by norm_num)))).1
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) ht 2
  have h₄ := pow_le_pow_left₀ (abs_nonneg _) ht 4
  rw [sq_abs] at h₂
  have hlow : 87/100 ≤ Real.cos (x/2) := by linarith only [hs,h₂,h₄]
  have he := Real.cos_two_mul (x/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
  nlinarith only [he,hlow]

theorem phaseFactor_sub (x y : ℝ) : phaseFactor (x-y) = phaseFactor x * conj (phaseFactor y) := by
  unfold phaseFactor
  rw [← Complex.exp_conj,← Complex.exp_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_sub]
  congr 1
  ring

variable {ι : Type*} [Fintype ι]

theorem phaseFactor_square (x : ι → ℝ) :
    ‖∑ a, phaseFactor (x a)‖ ^ 2 = ∑ a, ∑ b, (phaseFactor (x a - x b)).re := by
  simp_rw [phaseFactor_sub, ← Complex.re_sum]
  rw [← Finset.sum_mul_sum, ← map_sum, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

theorem phaseFactor_square_lower (x : ι → ℝ) (hx : ∀ a, |x a| ≤ 1) :
    ((Fintype.card ι : ℝ) / 2)^2 ≤ ∑ a, ∑ b, (phaseFactor (x a - x b)).re := by
  rw [← phaseFactor_square]
  apply pow_le_pow_left₀ (by positivity)
  apply le_trans _ (Complex.re_le_norm _)
  rw [Complex.re_sum]
  have h := Finset.sum_le_sum (s := Finset.univ) fun a _ => phaseFactor_re_lower (hx a)
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one_div] using h

theorem finite_test [Nonempty ι] (Y : ι → (ℕ → ℝ) → ℝ) (hY : ∀ a, Measurable (Y a))
    {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ a b : ι, a ≠ b → ‖∫ ω, phaseFactor (Y a ω - Y b ω) ∂model‖ ≤ D) :
    model.real {ω | ∀ a, |Y a ω| ≤ 1} ≤ 4 * (1 / (Fintype.card ι : ℝ) + D) := by
  classical
  let E := {ω | ∀ a, |Y a ω| ≤ 1}
  let M := (Fintype.card ι : ℝ)
  have hp : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hm : MeasurableSet E := by
    rw [show E = ⋂ a, {ω | |Y a ω| ≤ 1} by ext; simp [E]]
    exact MeasurableSet.iInter fun a => measurableSet_le (_root_.continuous_abs.measurable.comp (hY a)) measurable_const
  let Z (a b : ι) (ω : ℕ → ℝ) := phaseFactor (Y a ω - Y b ω)
  let W (a b : ι) (ω : ℕ → ℝ) := (Z a b ω).re
  have hz (a b : ι) : Integrable (Z a b) model := by
    have me : Measurable (Z a b) :=
      (((hY a).sub (hY b)).complex_ofReal.mul_const I).cexp
    refine (integrable_const (1:ℝ)).mono' me.aestronglyMeasurable ?_
    exact Eventually.of_forall fun _ => (norm_phaseFactor _).le
  have hw (a b : ι) : Integrable (W a b) model := (hz a b).re
  have hw' (a : ι) : Integrable (fun ω => ∑ b, W a b ω) model :=
    integrable_finset_sum _ fun b _ => hw a b
  have hr : Integrable (fun ω => ∑ a, ∑ b, W a b ω) model :=
    integrable_finset_sum _ fun a _ => hw' a
  have hc := (integrable_const (μ := model) ((M/2)^2)).indicator hm
  have hj : (∫ ω, E.indicator (fun _ => (M/2)^2) ω ∂model) ≤
      ∫ ω, ∑ a, ∑ b, W a b ω ∂model := by
    apply integral_mono hc hr
    intro ω
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]
      exact phaseFactor_square_lower (fun a => Y a ω) hω
    · rw [Set.indicator_of_not_mem hω]
      exact (sq_nonneg _).trans_eq (phaseFactor_square (fun a => Y a ω))
  rw [integral_indicator hm,setIntegral_const,smul_eq_mul,
    integral_finset_sum _ (fun a _ => hw' a)] at hj
  have hbound (a b : ι) : (∫ ω, W a b ω ∂model) ≤ (if a = b then 1 else 0) + D := by
    by_cases he : a = b
    · subst b
      simpa [W,Z,phaseFactor] using hD
    · rw [if_neg he, zero_add]
      have heq : (∫ ω, W a b ω ∂model) = (∫ ω, Z a b ω ∂model).re := integral_re (hz a b)
      exact heq.trans_le ((Complex.re_le_norm _).trans (h a b he))
  have hrow (a : ι) : (∫ ω, ∑ b, W a b ω ∂model) ≤ 1 + M*D := by
    rw [integral_finset_sum _ (fun b _ => hw a b)]
    have hs := Finset.sum_le_sum (s := Finset.univ) fun b _ => hbound a b
    simpa [Finset.sum_add_distrib,M] using hs
  have hfull := hj.trans (Finset.sum_le_sum fun a _ => hrow a)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hfull
  apply le_of_mul_le_mul_right _ (show 0 < (M/2)^2 by positivity)
  refine hfull.trans_eq ?_
  change M * (1 + M*D) = 4 * (1/M + D) * (M/2)^2
  field_simp
  ring

end Hopkins
