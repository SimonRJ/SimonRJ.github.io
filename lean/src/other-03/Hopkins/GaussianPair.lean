import Hopkins.SaddlePrefactor
import Hopkins.PhaseDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Paired Gaussian phases, orientation and Hessian limits

The phase multiplier at a saddle is computed with the principal
logarithm. The paired multiplier has no dependence on the unit tangent.
The lemmas here concern the multiplier itself, separate from the
evaluation and domination of the local integrals.
-/
noncomputable section
namespace Hopkins
open Filter Topology
open scoped ComplexConjugate

def saddleBeta (g : ℂ → ℂ) (q : ℝ) (z : ℂ) := z ^ 2 * iteratedDeriv 2 g z + (q:ℂ)

def gaussianTangent (m : ℕ) (α β : ℂ) :=
  α ^ (m ^ 2) * Complex.exp (-((m ^ 2 : ℕ) : ℂ) * Complex.log (β * α ^ 2) / 2)

theorem gaussian_tangent_conj (m : ℕ) {α β : ℂ} (h : 0 < (β * α ^ 2).re) :
    gaussianTangent m (conj α) (conj β) = conj (gaussianTangent m α β) := by
  have hn : (β * α ^ 2).arg ≠ Real.pi :=
    fun he => not_lt.mpr h.le (Complex.arg_eq_pi_iff.mp he).1
  unfold gaussianTangent
  rw [map_mul, map_pow, ← Complex.exp_conj, map_div₀, map_mul, ← Complex.log_conj _ hn]
  simp [map_ofNat]

theorem gaussian_tangent_norm (m : ℕ) {α β : ℂ} (hα : ‖α‖ = 1) (hβ : β ≠ 0) :
    Complex.normSq (gaussianTangent m α β) = ‖β‖⁻¹ ^ (m ^ 2) := by
  have hp := norm_pos_iff.mpr hβ
  rw [Complex.normSq_eq_norm_sq, gaussianTangent, norm_mul, norm_pow,
    hα, one_pow, one_mul, Complex.norm_exp, ← Real.exp_nat_mul]
  rw [show (-((m^2 : ℕ):ℂ) * Complex.log (β * α ^ 2) / 2) =
    (((-((m^2 : ℕ):ℝ) : ℝ) : ℂ) * Complex.log (β * α ^ 2)) / ((2:ℝ):ℂ) by push_cast; rfl,
    Complex.div_ofReal_re, Complex.re_ofReal_mul, Complex.log_re, norm_mul,
    norm_pow, hα, one_pow, mul_one]
  rw [show ((↑(2 : ℕ) : ℝ) * (-((m^2 : ℕ):ℝ) * Real.log ‖β‖ / 2)) =
      -(↑(m^2 : ℕ) * Real.log ‖β‖) by push_cast; ring]
  rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hp, inv_pow]

/-- A paired contribution is exactly the inverse Hessian modulus to
the square of the multiplicity, including odd squares. -/
theorem gaussian_pair (m : ℕ) {α β : ℂ} (hα : ‖α‖ = 1) (h : 0 < (β * α ^ 2).re) :
    gaussianTangent m α β * gaussianTangent m (conj α) (conj β) =
      ((‖β‖⁻¹ ^ (m ^ 2) : ℝ) : ℂ) := by
  have hn : β ≠ 0 := by
    rintro rfl
    simp at h
  rw [gaussian_tangent_conj m h, Complex.mul_conj, gaussian_tangent_norm m hα hn]

def rawTangent (c : ℝ → ℂ) (t : ℝ) := deriv c t / (Complex.I * c t)
def unitTangent (c : ℝ → ℂ) (t : ℝ) :=
  rawTangent c t / (‖rawTangent c t‖ : ℂ)

theorem raw_tangent_ne_zero {c : ℝ → ℂ} {g : ℂ → ℂ} {q t : ℝ}
    (hp : PeakAt c g q t) (hc : c t ≠ 0) : rawTangent c t ≠ 0 :=
  div_ne_zero hp.2.1 (mul_ne_zero Complex.I_ne_zero hc)

theorem unit_tangent_norm {c : ℝ → ℂ} {g : ℂ → ℂ} {q t : ℝ}
    (hp : PeakAt c g q t) (hc : c t ≠ 0) : ‖unitTangent c t‖ = 1 := by
  rw [unitTangent, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr (raw_tangent_ne_zero hp hc))]

private theorem conj_deriv_real {f : ℝ → ℂ} {t : ℝ} {d : ℂ} (hf : HasDerivAt f d t) :
    HasDerivAt (fun x => conj (f x)) (conj d) t :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hf

theorem unit_tangent_conj {c : ℝ → ℂ} {g : ℂ → ℂ} {q t : ℝ}
    (hc : ∀ s ∈ Set.Icc (0:ℝ) 1, c (1-s) = conj (c s))
    (ht : t ∈ Set.Ioo (0:ℝ) 1) (hp : PeakAt c g q t) (hp' : PeakAt c g q (1-t)) :
    unitTangent c (1-t) = conj (unitTangent c t) := by
  have h := conj_deriv_real (hp.1.differentiableAt (by norm_num)).hasDerivAt
  have h' := (hp'.1.differentiableAt (by norm_num)).hasDerivAt.scomp t
    ((hasDerivAt_id' t).const_sub 1)
  have he : (fun s : ℝ => c (1-s)) =ᶠ[𝓝 t] (fun s => conj (c s)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact hc s ⟨hs.1.le,hs.2.le⟩
  have hd : deriv c (1-t) = -conj (deriv c t) := by
    have hh := h'.unique (h.congr_of_eventuallyEq he)
    simpa using congrArg Neg.neg hh
  have hr : rawTangent c (1-t) = conj (rawTangent c t) := by
    rw [rawTangent, hd, hc t ⟨ht.1.le,ht.2.le⟩, rawTangent, map_div₀,
      map_mul, Complex.conj_I, neg_mul, div_neg, neg_div]
  rw [unitTangent, unitTangent, hr, Complex.norm_conj, map_div₀, Complex.conj_ofReal]

private theorem derivative_along_real {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g z) :
    HasDerivAt (fun y : ℝ => g (z + y)) (deriv g z) 0 := by
  have he : HasDerivAt (fun y : ℂ => g (z + y)) (deriv g z) (↑(0:ℝ)) := by
    have hh := (hasDerivAt_id' (↑(0:ℝ) : ℂ)).const_add z
    have hd : HasDerivAt g (deriv g z) (z + (↑(0:ℝ) : ℂ)) := by simpa using hg.hasDerivAt
    simpa only [Function.comp_def, mul_one] using hd.comp (↑(0:ℝ) : ℂ) hh
  exact he.comp_ofReal

theorem derivative_real_coeffs {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hs : ∀ z ∈ Metric.ball (0 : ℂ) 1, g (conj z) = conj (g z))
    {z : ℂ} (hz : z ∈ Metric.ball (0:ℂ) 1) : deriv g (conj z) = conj (deriv g z) := by
  have hc : conj z ∈ Metric.ball (0:ℂ) 1 := by simpa [Metric.mem_ball] using hz
  have h := derivative_along_real (hg.differentiableAt (Metric.isOpen_ball.mem_nhds hc))
  have h' := conj_deriv_real
    (derivative_along_real (hg.differentiableAt (Metric.isOpen_ball.mem_nhds hz)))
  apply h.unique
  apply h'.congr_of_eventuallyEq
  have ht : Tendsto (fun y : ℝ => z + y) (𝓝 0) (𝓝 z) := by
    simpa using (Complex.continuous_ofReal.tendsto (0:ℝ)).const_add z
  filter_upwards [ht.eventually (Metric.isOpen_ball.mem_nhds hz)] with y hy
  simpa only [map_add, Complex.conj_ofReal] using hs _ hy

theorem saddle_beta_conj {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hs : ∀ z ∈ Metric.ball (0 : ℂ) 1, g (conj z) = conj (g z))
    {z : ℂ} (hz : z ∈ Metric.ball (0:ℂ) 1) (q : ℝ) :
    saddleBeta g q (conj z) = conj (saddleBeta g q z) := by
  have hd : DifferentiableOn ℂ (deriv g) (Metric.ball 0 1) :=
    (hg.analyticOnNhd Metric.isOpen_ball).deriv.differentiableOn
  have he := derivative_real_coeffs hd (fun _ h => derivative_real_coeffs hg hs h) hz
  rw [saddleBeta, saddleBeta, iteratedDeriv_succ, iteratedDeriv_one, he,
    map_add, map_mul, map_pow, Complex.conj_ofReal]

end Hopkins
