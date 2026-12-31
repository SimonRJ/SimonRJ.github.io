import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-!
# The logistic law

The limit shape of random partitions leads to a logistic random variable. This file contains its
characteristic function, its moments and a difference equation.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Real
namespace SignLaws.Shape

/-- The logistic variable as a function of a uniform one. -/
def lx (u : ℝ) : ℝ := Real.log (u/(1-u))/(2*π)

/-- The logistic law with the density `π/(2 cosh²(π x))`. -/
def nu : Measure ℝ := Measure.map lx (volume.restrict (Ioo 0 1))

theorem lx_meas : Measurable lx := by unfold lx; fun_prop

instance : IsProbabilityMeasure nu := by
  constructor
  unfold nu
  rw [Measure.map_apply lx_meas MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]
  simp

theorem nu_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hf : AEStronglyMeasurable f nu) : ∫ x, f x ∂nu = ∫ u in Ioo (0:ℝ) 1, f (lx u) :=
  integral_map lx_meas.aemeasurable hf

theorem nu_integrable {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : AEStronglyMeasurable f nu) :
    Integrable f nu ↔ IntegrableOn (fun u => f (lx u)) (Ioo (0:ℝ) 1) :=
  integrable_map_measure hf lx_meas.aemeasurable

theorem lx_neg (u : ℝ) : lx (1-u) = -lx u := by
  unfold lx
  rw [sub_sub_cancel,← neg_div,← Real.log_inv,inv_div]

theorem nu_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hf : Continuous f) : ∫ x, f (-x) ∂nu = ∫ x, f x ∂nu := by
  rw [nu_integral hf.aestronglyMeasurable,
    nu_integral (f:=fun x => f (-x)) (hf.comp continuous_neg).aestronglyMeasurable,
    ← integral_Ioc_eq_integral_Ioo,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,← intervalIntegral.integral_of_le zero_le_one]
  have := intervalIntegral.integral_comp_sub_left (a:=0) (b:=1) (fun u => f (lx u)) (1:ℝ)
  rw [sub_self,sub_zero] at this
  rw [← this]
  simp_rw [lx_neg]

theorem gamma_two : Complex.Gamma 2 = 1 := by
  rw [show (2:ℂ) = 1+1 by norm_num,Complex.Gamma_add_one 1 one_ne_zero,Complex.Gamma_one,mul_one]

theorem first_moment {a : ℂ} (ha : 0 < a.re) :
    ∫ s in Ioi (0:ℝ), (s:ℂ)*Complex.exp (-a*s) = 1/a^2 := by
  have a0 : a ≠ 0 := by rintro rfl; simp at ha
  have n (s : ℝ) : ‖Complex.exp (-a*s)‖ = Real.exp (-(a.re*s)) := by
    rw [Complex.norm_exp]; congr 1; simp
  have d (s : ℝ) : HasDerivAt (fun s : ℝ => -((s:ℂ)/a+1/a^2)*Complex.exp (-a*s))
      ((s:ℂ)*Complex.exp (-a*s)) s := by
    have h1 : HasDerivAt (fun s : ℝ => -((s:ℂ)/a+1/a^2)) (-(1/a)) s :=
      ((Complex.ofRealCLM.hasDerivAt.div_const a).add_const _).neg
    have h2 : HasDerivAt (fun s : ℝ => -a*(s:ℂ)) (-a) s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x:=s)).const_mul (-a)
    convert h1.mul h2.cexp using 1
    field_simp; ring
  have t1 : Tendsto (fun s : ℝ => s*Real.exp (-(a.re*s))) atTop (𝓝 0) := by
    have := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 a.re ha
    simpa using this
  have t0 : Tendsto (fun s : ℝ => Real.exp (-(a.re*s))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)
  have lim : Tendsto (fun s : ℝ => -((s:ℂ)/a+1/a^2)*Complex.exp (-a*s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have g : Tendsto (fun s : ℝ => ‖a‖⁻¹*(s*Real.exp (-(a.re*s))) + ‖1/a^2‖*Real.exp (-(a.re*s)))
        atTop (𝓝 0) := by
      have := (t1.const_mul ‖a‖⁻¹).add (t0.const_mul ‖1/a^2‖)
      rwa [mul_zero,mul_zero,add_zero] at this
    refine squeeze_zero' (Eventually.of_forall fun s => norm_nonneg _) ?_ g
    filter_upwards [eventually_ge_atTop 0] with s hs
    rw [norm_mul,norm_neg,n]
    have := norm_add_le ((s:ℂ)/a) (1/a^2)
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs] at this
    calc _ ≤ (s/‖a‖+‖1/a^2‖)*Real.exp (-(a.re*s)) :=
          mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      _ = _ := by ring
  have int : IntegrableOn (fun s : ℝ => (s:ℂ)*Complex.exp (-a*s)) (Ioi 0) := by
    have g := (integrableOn_exp_mul_Ioi (a:=-(a.re/2)) (by linarith) 0).const_mul (2/a.re)
    refine Integrable.mono' g (by fun_prop : Continuous fun s : ℝ =>
      (s:ℂ)*Complex.exp (-a*s)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs : 0 < s := hs
    rw [norm_mul,n,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,div_mul_eq_mul_div,le_div_iff₀ ha]
    have e : Real.exp (-(a.re*s)) = Real.exp (-(a.re/2)*s)*Real.exp (-(a.re/2)*s) := by
      rw [← Real.exp_add]; congr 1; ring
    have k : (a.re/2*s)*Real.exp (-(a.re/2)*s) ≤ 1 := by
      have := Real.add_one_le_exp (a.re/2*s)
      rw [show -(a.re/2)*s = -(a.re/2*s) by ring,Real.exp_neg,← div_eq_mul_inv,
        div_le_one (Real.exp_pos _)]
      linarith
    rw [e]
    nlinarith [Real.exp_pos (-(a.re/2)*s)]
  have := integral_Ioi_of_hasDerivAt_of_tendsto (d 0).continuousAt.continuousWithinAt
    (fun s _ => d s) int lim
  rw [this]; simp

theorem ratio_cpow {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (z : ℂ) :
    (u:ℂ)^z*(1-(u:ℂ))^(-z) = Complex.exp (2*π*z*lx u) := by
  have a : 0 < u := hu.1
  have b : 0 < 1-u := sub_pos.mpr hu.2
  have p := Real.pi_pos
  have b' : (1-(u:ℂ)) = ((1-u:ℝ):ℂ) := by push_cast; ring
  rw [b',Complex.cpow_def_of_ne_zero (by exact_mod_cast a.ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast b.ne'),← Complex.exp_add,
    ← Complex.ofReal_log a.le,← Complex.ofReal_log b.le]
  congr 1
  unfold lx
  rw [Real.log_div a.ne' b.ne']
  have : (π:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  push_cast; field_simp; ring

/-- Exponential moments. -/
theorem beta_form {z : ℂ} (h1 : -1 < z.re) (h2 : z.re < 1) :
    Integrable (fun x : ℝ => Complex.exp (2*π*z*x)) nu ∧
    ∫ x, Complex.exp (2*π*z*x) ∂nu = Complex.Gamma (1+z)*Complex.Gamma (1-z) := by
  have m : AEStronglyMeasurable (fun x : ℝ => Complex.exp (2*π*z*x)) nu :=
    (by fun_prop : Continuous fun x : ℝ => Complex.exp (2*π*z*x)).aestronglyMeasurable
  have r1 : 0 < (1+z).re := by simp; linarith
  have r2 : 0 < (1-z).re := by simp; linarith
  have c := Complex.betaIntegral_convergent r1 r2
  have e : EqOn (fun x : ℝ => (x:ℂ)^(1+z-1)*(1-(x:ℂ))^(1-z-1))
      (fun u => Complex.exp (2*π*z*lx u)) (Ioo 0 1) := by
    intro u hu
    beta_reduce
    rw [← ratio_cpow hu z]; congr 2 <;> ring
  constructor
  · rw [nu_integrable m]
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at c
    exact c.congr_fun e measurableSet_Ioo
  · rw [nu_integral m,Complex.Gamma_mul_Gamma_eq_betaIntegral r1 r2,
      show 1+z+(1-z) = 2 by ring,gamma_two,one_mul]
    unfold Complex.betaIntegral
    rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
    exact (setIntegral_congr_fun measurableSet_Ioo e).symm

/-- The characteristic function. -/
theorem char_fun {s : ℝ} (hs : 0 < s) :
    ∫ x : ℝ, Complex.exp (-(s*(Complex.I*x))) ∂nu = (((s/2)/Real.sinh (s/2) : ℝ) : ℂ) := by
  have p := Real.pi_pos
  have pc : (π:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  have sc : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  set z : ℂ := -(s*Complex.I/(2*π))
  have hz : z = ((-(s/(2*π)):ℝ):ℂ)*Complex.I := by unfold z; push_cast; ring
  have r : z.re = 0 := by rw [hz,Complex.re_ofReal_mul,Complex.I_re,mul_zero]
  have b := (beta_form (z:=z) (by rw [r]; norm_num) (by rw [r]; norm_num)).2
  have z0 : z ≠ 0 := by
    unfold z
    exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero sc Complex.I_ne_zero) (by simp [pc]))
  have sh : Real.sinh (s/2) ≠ 0 := (Real.sinh_pos_iff.mpr (by linarith)).ne'
  rw [show 1+z = z+1 by ring,Complex.Gamma_add_one z z0,mul_assoc z,
    Complex.Gamma_mul_Gamma_one_sub] at b
  have e : (π:ℂ)*z = -(((s/2:ℝ):ℂ)*Complex.I) := by unfold z; push_cast; field_simp; ring
  rw [e,Complex.sin_neg,Complex.sin_mul_I,← Complex.ofReal_sinh] at b
  have l : (fun x : ℝ => Complex.exp (-(s*(Complex.I*x)))) = fun x : ℝ => Complex.exp (2*π*z*x) := by
    funext x; congr 1; unfold z; field_simp; ring
  rw [l,b]
  have shc : ((Real.sinh (s/2):ℝ):ℂ) ≠ 0 := by exact_mod_cast sh
  unfold z
  rw [Complex.ofReal_div]
  push_cast
  push_cast at shc
  have := Complex.I_ne_zero
  field_simp; ring

theorem moment_int (m : ℕ) : Integrable (fun x : ℝ => |x|^m) nu := by
  have p := Real.pi_pos
  have a := (beta_form (z:=(1/2:ℝ)) (by norm_num) (by norm_num)).1.norm
  have b := (beta_form (z:=(-(1/2):ℝ)) (by norm_num) (by norm_num)).1.norm
  refine ((a.add b).const_mul (m.factorial/π^m)).mono'
    (by fun_prop : Continuous fun x : ℝ => |x|^m).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have k := Real.pow_div_factorial_le_exp (π*|x|) (by positivity) m
  simp only [Pi.add_apply,Complex.norm_exp]
  have e1 : (2*(π:ℂ)*((1/2:ℝ):ℂ)*x).re = π*x := by
    rw [show 2*(π:ℂ)*((1/2:ℝ):ℂ)*x = ((π*x:ℝ):ℂ) by push_cast; ring,Complex.ofReal_re]
  have e2 : (2*(π:ℂ)*((-(1/2):ℝ):ℂ)*x).re = -(π*x) := by
    rw [show 2*(π:ℂ)*((-(1/2):ℝ):ℂ)*x = ((-(π*x):ℝ):ℂ) by push_cast; ring,Complex.ofReal_re]
  rw [e1,e2]
  have t : Real.exp (π*|x|) ≤ Real.exp (π*x) + Real.exp (-(π*x)) := by
    rcases abs_cases x with ⟨h,-⟩|⟨h,-⟩ <;> rw [h]
    · linarith [Real.exp_pos (-(π*x))]
    · rw [mul_neg]; linarith [Real.exp_pos (π*x)]
  rw [mul_pow,div_le_iff₀ (by positivity)] at k
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  calc _ = π^m*|x|^m := by ring
    _ ≤ Real.exp (π*|x|)*m.factorial := k
    _ ≤ (Real.exp (π*x) + Real.exp (-(π*x)))*m.factorial := by gcongr
    _ = _ := by ring

/-- The law charges every left half-line. -/
theorem left_mass (y : ℝ) : 0 < (nu (Iic (-y))).toReal := by
  have p := Real.pi_pos
  have h : 0 < nu (Iic (-y)) := by
    unfold nu
    rw [Measure.map_apply lx_meas measurableSet_Iic,Measure.restrict_apply (lx_meas measurableSet_Iic)]
    set δ := min (1/2) (Real.exp (-(2*π*y))/2)
    have δ0 : 0 < δ := lt_min (by norm_num) (by positivity)
    have sub : Ioo 0 δ ⊆ lx ⁻¹' Iic (-y) ∩ Ioo 0 1 := by
      intro u hu
      have h1 : u < 1/2 := hu.2.trans_le (min_le_left _ _)
      have h2 : u < Real.exp (-(2*π*y))/2 := hu.2.trans_le (min_le_right _ _)
      have u0 := hu.1
      refine ⟨?_,u0,by linarith⟩
      show Real.log (u/(1-u))/(2*π) ≤ -y
      rw [div_le_iff₀ (by positivity),Real.log_le_iff_le_exp (div_pos u0 (by linarith)),
        div_le_iff₀ (by linarith),show -y*(2*π) = -(2*π*y) by ring]
      nlinarith [Real.exp_pos (-(2*π*y))]
    refine lt_of_lt_of_le ?_ (measure_mono sub)
    simp [δ0]
  exact ENNReal.toReal_pos h.ne' (measure_ne_top _ _)

/-- The transform of the law. -/
def T (w : ℂ) : ℂ := ∫ x : ℝ, 1/(w+Complex.I*x) ∂nu

theorem re_shift (w : ℂ) (x : ℝ) : (w+Complex.I*x).re = w.re := by simp
theorem im_shift (w : ℂ) (x : ℝ) : (w+Complex.I*x).im = w.im+x := by simp

theorem shift_ne {w : ℂ} (hw : 0 < w.re) (x : ℝ) : w+Complex.I*x ≠ 0 := by
  intro h
  have := re_shift w x
  rw [h] at this; simp at this; linarith

theorem inv_bound {w : ℂ} (hw : 0 < w.re) (x : ℝ) : ‖1/(w+Complex.I*x)‖ ≤ 1/w.re := by
  rw [norm_div,norm_one]
  apply one_div_le_one_div_of_le hw
  have := Complex.abs_re_le_norm (w+Complex.I*x)
  rw [re_shift] at this
  exact (le_abs_self _).trans this

theorem T_int {w : ℂ} (hw : 0 < w.re) : Integrable (fun x : ℝ => 1/(w+Complex.I*x)) nu := by
  refine Integrable.mono' (integrable_const (1/w.re)) ?_ (Eventually.of_forall (inv_bound hw))
  exact (Continuous.div continuous_const (by fun_prop) (shift_ne hw)).aestronglyMeasurable

theorem T_bound {w : ℂ} (hw : 0 < w.re) : ‖T w‖ ≤ 1/w.re := by
  refine (norm_integral_le_of_norm_le_const (Eventually.of_forall (inv_bound hw))).trans ?_
  simp

/-- The difference equation. -/
theorem T_step {w : ℂ} (hw : 0 < w.re) : T w - T (w+1) = 1/(w+1/2)^2 := by
  have hw1 : 0 < (w+1).re := by simp; linarith
  have pt (x : ℝ) : 1/(w+Complex.I*x) - 1/(w+1+Complex.I*x) =
      ∫ s in Ioi (0:ℝ), Complex.exp (-(s*w))*(1-Complex.exp (-s))*Complex.exp (-(s*(Complex.I*x))) := by
    have lap (z : ℂ) (hz : 0 < z.re) : IntegrableOn (fun s : ℝ => Complex.exp (-z*s)) (Ioi 0) ∧
        ∫ s in Ioi (0:ℝ), Complex.exp (-z*s) = 1/z := by
      have n : (-z).re < 0 := by simp; exact hz
      refine ⟨integrableOn_exp_mul_complex_Ioi n 0,?_⟩
      rw [integral_exp_mul_complex_Ioi n]; simp
    obtain ⟨i1,e1⟩ := lap (w+Complex.I*x) (by rw [re_shift]; exact hw)
    obtain ⟨i2,e2⟩ := lap (w+1+Complex.I*x) (by rw [re_shift]; exact hw1)
    rw [← e1,← e2,← integral_sub i1 i2]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    beta_reduce
    rw [mul_sub,sub_mul,mul_one,← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
    congr 2 <;> ring
  have m : 0 < (w+1/2).re := by simp; linarith
  unfold T
  rw [← integral_sub (T_int hw) (T_int hw1)]
  simp_rw [pt]
  rw [integral_integral_swap]
  · have in1 : ∀ s ∈ Ioi (0:ℝ), ∫ x : ℝ, Complex.exp (-(s*w))*(1-Complex.exp (-s))*
        Complex.exp (-(s*(Complex.I*x))) ∂nu = (s:ℂ)*Complex.exp (-(w+1/2)*s) := by
      intro s hs
      have hs : 0 < s := hs
      rw [integral_const_mul,char_fun hs]
      have sh : 0 < Real.sinh (s/2) := Real.sinh_pos_iff.mpr (by linarith)
      have shc : ((Real.sinh (s/2):ℝ):ℂ) ≠ 0 := by exact_mod_cast sh.ne'
      have key : (1-Complex.exp (-s))*(((s/2)/Real.sinh (s/2) : ℝ) : ℂ) = s*Complex.exp (-(s/2)) := by
        have : (1-Complex.exp (-s)) = 2*((Real.sinh (s/2):ℝ):ℂ)*Complex.exp (-(s/2)) := by
          rw [Real.sinh_eq]
          push_cast
          rw [mul_div_cancel₀ _ two_ne_zero,sub_mul,← Complex.exp_add,← Complex.exp_add,
            show (s:ℂ)/2+-(s/2) = 0 by ring,show -((s:ℂ)/2)+-(s/2) = -s by ring,Complex.exp_zero]
        rw [this,Complex.ofReal_div]
        generalize ((Real.sinh (s/2):ℝ):ℂ) = q at shc
        generalize Complex.exp (-((s:ℂ)/2)) = r
        push_cast
        field_simp; ring
      rw [mul_assoc,key]
      rw [mul_left_comm,← Complex.exp_add]
      congr 2; ring
    rw [setIntegral_congr_fun measurableSet_Ioi in1]
    exact first_moment m
  · -- absolute convergence
    have c : Continuous (Function.uncurry fun (x s : ℝ) =>
        Complex.exp (-(s*w))*(1-Complex.exp (-s))*Complex.exp (-(s*(Complex.I*x)))) := by
      unfold Function.uncurry; fun_prop
    have g : Integrable (fun s : ℝ => 2*Real.exp (-w.re*s)) (volume.restrict (Ioi 0)) :=
      (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul 2
    have g2 : Integrable (fun z : ℝ × ℝ => (1:ℝ)*(2*Real.exp (-w.re*z.2)))
        (nu.prod (volume.restrict (Ioi 0))) := (integrable_const (1:ℝ)).mul_prod g
    refine Integrable.mono' g2 c.aestronglyMeasurable ?_
    have : ∀ᵐ z ∂(nu.prod (volume.restrict (Ioi (0:ℝ)))), z.2 ∈ Ioi (0:ℝ) := by
      have := Measure.quasiMeasurePreserving_snd (μ:=nu) (ν:=volume.restrict (Ioi (0:ℝ)))
      exact this.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [this] with z hz
    have hz : 0 < z.2 := hz
    unfold Function.uncurry
    rw [norm_mul,norm_mul,Complex.norm_exp,Complex.norm_exp]
    have e1 : (-((z.2:ℂ)*w)).re = -w.re*z.2 := by simp; ring
    have e2 : (-((z.2:ℂ)*(Complex.I*z.1))).re = 0 := by simp
    rw [e1,e2,Real.exp_zero,mul_one,one_mul,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one,Complex.norm_exp]
    have : Real.exp ((-(z.2:ℂ)).re) ≤ 1 := by rw [Real.exp_le_one_iff]; simp; exact hz.le
    linarith

end SignLaws.Shape
