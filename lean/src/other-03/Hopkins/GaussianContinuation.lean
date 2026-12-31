import Hopkins.GaussianMass
import Hopkins.GaussianPair
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Complex Gaussian integral for the local Vandermonde factor

Scale the real integration variables at positive real parameters.
Holomorphic continuation on the open right half-plane is justified
by an integrable majorant for the parameter derivative.
-/
noncomputable section
namespace Hopkins
open MeasureTheory Filter Topology Real Finset
open scoped ComplexConjugate

theorem gaussian_pairs_degree (m : ℕ) :
    m + 2 * (gaussianPairs m).card = m ^ 2 := by
  let S := (univ : Finset (Fin m × Fin m)).filter fun p => p.2 < p.1
  have hc : S.card = (gaussianPairs m).card := by
    apply card_bij (fun p _ => p.swap)
    · intro p hp
      simpa only [S, gaussianPairs, mem_filter,Prod.fst_swap,Prod.snd_swap,
        mem_univ, true_and] using hp
    · exact fun _ _ _ _ h => congrArg Prod.swap h
    · intro p hp
      refine ⟨p.swap,?_,rfl⟩
      simpa only [S, gaussianPairs, mem_filter,Prod.fst_swap,Prod.snd_swap,
        mem_univ, true_and] using hp
  have hd : Disjoint S (gaussianPairs m) := by
    apply disjoint_left.mpr
    intro p hp hh
    exact lt_asymm (mem_filter.mp hp).2 (mem_filter.mp hh).2
  have he : S ∪ gaussianPairs m = (univ : Finset (Fin m)).offDiag := by
    ext p
    simp only [S, gaussianPairs, mem_union, mem_filter, mem_univ, Finset.mem_offDiag, true_and]
    exact or_comm.trans ne_iff_lt_or_gt.symm
  have h := congrArg Finset.card he
  rw [card_union_of_disjoint hd, hc, offDiag_card, card_univ,Fintype.card_fin] at h
  have hl : m ≤ m*m := by nlinarith
  rw [sq]
  omega

theorem gaussian_scaled (m : ℕ) (a : ℝ) (x : Fin m → ℝ) :
    gaussianDensity 1 (a • x) =
      a ^ (2 * (gaussianPairs m).card) * gaussianDensity (a^2) x := by
  have he : gaussianRadius (a • x) = a ^ 2 * gaussianRadius x := by
    simp [gaussianRadius, smul_eq_mul, mul_pow,Finset.mul_sum]
  have hv : gaussianVandermonde (a • x) =
      a ^ (2 * (gaussianPairs m).card) * gaussianVandermonde x := by
    simp only [gaussianVandermonde, Pi.smul_apply, smul_eq_mul, ← mul_sub,
      mul_pow, Finset.prod_mul_distrib, Finset.prod_const, pow_mul]
  rw [gaussianDensity, gaussianDensity,he,hv,
    show -1 * (a^2 * gaussianRadius x) / 2 = -(a^2) * gaussianRadius x / 2 by ring]
  ring

theorem gaussian_real_scale (m : ℕ) {b : ℝ} (hb : 0 < b) :
    (∫ x : Fin m → ℝ, gaussianDensity b x) =
    ((√b)^(m^2))⁻¹ * ∫ x : Fin m → ℝ, gaussianDensity 1 x := by
  have he := Measure.integral_comp_smul_of_nonneg (volume : Measure (Fin m → ℝ))
    (gaussianDensity 1) (√b) (hR := sqrt_nonneg _)
  simp only [gaussian_scaled, sq_sqrt hb.le, Module.finrank_pi, Fintype.card_fin,
    smul_eq_mul, integral_const_mul] at he
  rw [← gaussian_pairs_degree,pow_add,mul_inv, mul_comm ((√b)^m)⁻¹, mul_assoc, ← he]
  rw [inv_mul_cancel_left₀ (pow_ne_zero _ (Real.sqrt_pos.2 hb).ne')]

def complexDensity {m : ℕ} (b : ℂ) (x : Fin m → ℝ) : ℂ :=
  Complex.exp (b * ((-(gaussianRadius x)/2 : ℝ) : ℂ)) * (gaussianVandermonde x : ℂ)

def complexDensityDeriv {m : ℕ} (b : ℂ) (x : Fin m → ℝ) : ℂ :=
  complexDensity b x * ((-(gaussianRadius x)/2 : ℝ) : ℂ)

def complexMass (m : ℕ) (b : ℂ) : ℂ :=
  (∫ x : Fin m → ℝ, complexDensity b x) / (((2*π)^m : ℝ) : ℂ)

variable {m : ℕ}

theorem complex_density_norm (b : ℂ) (x : Fin m → ℝ) :
    ‖complexDensity b x‖ = gaussianDensity b.re x := by
  rw [complexDensity,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im, mul_zero,sub_zero,Complex.norm_real,
    Real.norm_of_nonneg (gaussian_vandermonde_nonneg _),gaussianDensity,
    show b.re * (-gaussianRadius x / 2) = -b.re * gaussianRadius x / 2 by ring]

theorem complex_density_continuous (b : ℂ) : Continuous (complexDensity (m := m) b) :=
  (continuous_const.mul (Complex.continuous_ofReal.comp
    (gaussian_radius_continuous.neg.div_const (2:ℝ)))).cexp.mul
    (Complex.continuous_ofReal.comp gaussian_vandermonde_continuous)

theorem complex_density_integrable (m : ℕ) {b : ℂ} (hb : 0 < b.re) :
    Integrable (complexDensity (m := m) b) :=
  (gaussian_density_integrable m hb).mono' (complex_density_continuous _).aestronglyMeasurable
    (Eventually.of_forall fun x => (complex_density_norm b x).le)

theorem complex_density_has_deriv (b : ℂ) (x : Fin m → ℝ) :
    HasDerivAt (fun z => complexDensity z x) (complexDensityDeriv b x) b := by
  have h := (((hasDerivAt_id' b).mul_const ((-(gaussianRadius x)/2:ℝ):ℂ)).cexp).mul_const
    (gaussianVandermonde x : ℂ)
  unfold complexDensityDeriv complexDensity
  apply h.congr_deriv
  ring

theorem complex_density_deriv_bound {b : ℂ} (hb : 0 < b.re) {z : ℂ}
    (hz : z ∈ Metric.ball b (b.re/2)) (x : Fin m → ℝ) :
    ‖complexDensityDeriv z x‖ ≤ 4 / b.re * gaussianDensity (b.re/4) x := by
  have h := Metric.mem_ball.mp hz
  rw [dist_comm,dist_eq_norm] at h
  have h' := (Complex.re_le_norm (b-z)).trans_lt h
  rw [Complex.sub_re] at h'
  have hz' : b.re/2 ≤ z.re := by linarith
  let S := gaussianRadius x
  have hp : 0 ≤ S := gaussian_radius_nonneg x
  have he : S / 2 ≤ 4 / b.re * exp (b.re*S/8) := by
    rw [show S / 2 = 4/b.re * (b.re*S/8) by field_simp; ring]
    exact mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp (b.re*S/8)])
      (by positivity)
  have hl : -z.re * S / 2 + b.re*S/8 ≤ -(b.re/4)*S/2 := by
    linarith only [mul_le_mul_of_nonneg_right hz' hp]
  rw [complexDensityDeriv,norm_mul,complex_density_norm,Complex.norm_real,
    show (-(gaussianRadius x) / 2) = -(S / 2) by unfold S;ring,norm_neg,
    Real.norm_of_nonneg (by positivity : 0 ≤ S/2)]
  apply le_trans (mul_le_mul_of_nonneg_left he (gaussian_density_nonneg _ _))
  unfold gaussianDensity
  convert mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hl)
    (mul_nonneg (by positivity : 0 ≤ 4/b.re) (gaussian_vandermonde_nonneg x)) using 1 <;>
      simp only [Real.exp_add, S] <;> ring

theorem complex_mass_differentiable (m : ℕ) {b : ℂ} (hb : 0 < b.re) :
    DifferentiableAt ℂ (complexMass m) b := by
  have hd : Continuous (complexDensityDeriv (m := m) b) :=
    (complex_density_continuous b).mul (Complex.continuous_ofReal.comp
      (gaussian_radius_continuous.neg.div_const (2:ℝ)))
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := complexDensity (m := m)) (F' := complexDensityDeriv) (x₀ := b)
    (half_pos hb)
    (Eventually.of_forall fun z => (complex_density_continuous z).aestronglyMeasurable)
    (complex_density_integrable m hb) hd.aestronglyMeasurable
    (Eventually.of_forall fun x z hz => complex_density_deriv_bound hb hz x)
    ((gaussian_density_integrable m (by positivity : 0 < b.re / 4)).const_mul (4/b.re))
    (Eventually.of_forall fun x z _ => complex_density_has_deriv z x)
  exact hi.2.differentiableAt.div_const _


theorem complex_density_real (b : ℝ) (x : Fin m → ℝ) :
    complexDensity b x = (gaussianDensity b x : ℂ) := by
  rw [complexDensity, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
    gaussianDensity, show b * (-gaussianRadius x / 2) = -b * gaussianRadius x / 2 by ring]

private theorem exponential_scale {b : ℝ} (hb : 0 < b) (m : ℕ) :
    Complex.exp (-((m^2:ℕ):ℂ) * Complex.log b / 2) = (↑((√b ^ (m^2))⁻¹) : ℂ) := by
  have he : -((m^2:ℕ):ℂ) * Complex.log b / 2 =
      -((m^2:ℕ):ℂ) * ((Real.log (√b) : ℝ) : ℂ) := by
    rw [Real.log_sqrt hb.le, Complex.ofReal_div, Complex.ofReal_log hb.le]
    push_cast
    ring
  rw [he, neg_mul, Complex.exp_neg, Complex.exp_nat_mul, ← Complex.ofReal_exp,
    Real.exp_log (Real.sqrt_pos.mpr hb),Complex.ofReal_inv,Complex.ofReal_pow]

theorem complex_mass_real (m : ℕ) {b : ℝ} (hb : 0 < b) :
    complexMass m b = (gaussianMass m : ℂ) *
      Complex.exp (-((m^2:ℕ):ℂ) * Complex.log b / 2) := by
  unfold complexMass
  simp_rw [complex_density_real, integral_complex_ofReal, gaussian_real_scale m hb,
    exponential_scale hb, gaussianMass]
  push_cast
  ring

theorem complex_gaussian_evaluation (m : ℕ) {b : ℂ} (hb : 0 < b.re) :
    complexMass m b = (gaussianMass m : ℂ) *
      Complex.exp (-((m^2:ℕ):ℂ) * Complex.log b / 2) := by
  let U := {z : ℂ | 0 < z.re}
  let G := fun z : ℂ => (gaussianMass m : ℂ) *
      Complex.exp (-((m^2:ℕ):ℂ) * Complex.log z / 2)
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hi : AnalyticOnNhd ℂ (complexMass m) U := by
    apply DifferentiableOn.analyticOnNhd _ ho
    exact fun _ hz => (complex_mass_differentiable m hz).differentiableWithinAt
  have hg : AnalyticOnNhd ℂ G U := by
    apply DifferentiableOn.analyticOnNhd _ ho
    intro z hz
    have hl := Complex.differentiableAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl hz))
    exact (((hl.const_mul _).div_const _).cexp.const_mul _).differentiableWithinAt
  have hfreq : ∃ᶠ z in 𝓝[≠] (1:ℂ), complexMass m z = G z := by
    have ht : Tendsto Complex.ofReal (𝓝[>] (1:ℝ)) (𝓝[≠] (1:ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa using (Complex.continuous_ofReal.tendsto (1:ℝ)).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi 1))
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact Complex.ofReal_ne_one.mpr (ne_of_gt hx)
    apply frequently_iff_forall_eventually_exists_and.mpr
    intro P hp
    obtain ⟨r,hP,hr⟩ := ((ht.eventually hp).and
      (show ∀ᶠ x in 𝓝[>] (1:ℝ), 1 < x from self_mem_nhdsWithin)).exists
    exact ⟨(r:ℂ),complex_mass_real m (zero_lt_one.trans hr),hP⟩
  exact hi.eqOn_of_preconnected_of_frequently_eq hg (convex_halfSpace_re_gt 0).isPreconnected
    (show (1:ℂ) ∈ U by simp [U]) hfreq hb

/-- The complex Gaussian integral at the tangent-rotated Hessian. -/
theorem rotated_gaussian_mass (m : ℕ) {α β : ℂ} (h : 0 < (β * α^2).re) :
    α ^ (m^2) * complexMass m (β * α^2) = (gaussianMass m : ℂ) * gaussianTangent m α β := by
  rw [complex_gaussian_evaluation m h,gaussianTangent]
  ring

/-- The Gaussian values at a conjugate pair include all directional
phase factors, so their product is positive real. -/
theorem paired_gaussian_mass (m : ℕ) {α β : ℂ} (hα : ‖α‖ = 1)
    (h : 0 < (β * α^2).re) :
    (α ^ (m^2) * complexMass m (β * α^2)) *
      (conj α ^ (m^2) * complexMass m (conj β * conj α ^ 2)) =
        ((gaussianMass m ^ 2 * ‖β‖⁻¹ ^ (m^2) : ℝ) : ℂ) := by
  have h' : 0 < (conj β * conj α ^ 2).re := by
    rw [← map_pow,← map_mul,Complex.conj_re]
    exact h
  rw [rotated_gaussian_mass m h,rotated_gaussian_mass m h',Complex.ofReal_mul,
    Complex.ofReal_pow,← gaussian_pair m hα h]
  ring

end Hopkins
