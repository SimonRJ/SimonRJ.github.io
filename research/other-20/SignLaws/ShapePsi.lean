import SignLaws.ShapeLaw
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The logarithm of the reciprocal Cauchy transform

`Psi w` is the digamma function at `w + 1/2`. Here it is defined by the logistic law. The file
gives its derivative, its difference equation and bounds for its imaginary part.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Real
namespace SignLaws.Shape

/-- The mean logarithm. -/
def L (w : ℂ) : ℂ := ∫ x : ℝ, Complex.log (w+Complex.I*x) ∂nu

def Psi (w : ℂ) : ℂ := L (w+1) - 1/(w+1/2)

theorem log_bound {z : ℂ} {a : ℝ} (ha : 0 < a) (h : a ≤ ‖z‖) :
    ‖Complex.log z‖ ≤ ‖z‖ + 1/a + π := by
  have z0 : 0 < ‖z‖ := ha.trans_le h
  have e : Complex.log z = (Real.log ‖z‖ : ℂ) + Complex.arg z*Complex.I := rfl
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real]
  have a1 : ‖Complex.arg z‖ ≤ π := Complex.abs_arg_le_pi z
  have a2 : ‖Real.log ‖z‖‖ ≤ ‖z‖ + 1/a := by
    rw [Real.norm_eq_abs,abs_le]
    have h1 := Real.log_le_sub_one_of_pos z0
    have h2 := Real.one_sub_inv_le_log_of_pos z0
    have h3 : ‖z‖⁻¹ ≤ 1/a := by rw [← one_div]; exact one_div_le_one_div_of_le ha h
    have h4 : 0 < 1/a := by positivity
    constructor <;> linarith
  linarith

theorem re_le_norm_shift (w : ℂ) (x : ℝ) : w.re ≤ ‖w+Complex.I*x‖ := by
  have := Complex.abs_re_le_norm (w+Complex.I*x)
  rw [re_shift] at this
  exact (le_abs_self _).trans this

theorem norm_shift_le (w : ℂ) (x : ℝ) : ‖w+Complex.I*x‖ ≤ ‖w‖ + |x| := by
  refine (norm_add_le _ _).trans ?_
  simp

theorem slit_shift {w : ℂ} (hw : 0 < w.re) (x : ℝ) : w+Complex.I*x ∈ Complex.slitPlane :=
  Or.inl (by rw [re_shift]; exact hw)

theorem log_cont {w : ℂ} (hw : 0 < w.re) : Continuous fun x : ℝ => Complex.log (w+Complex.I*x) :=
  Continuous.clog (by fun_prop) fun x => slit_shift hw x

theorem log_int {w : ℂ} (hw : 0 < w.re) :
    Integrable (fun x : ℝ => Complex.log (w+Complex.I*x)) nu := by
  have g : Integrable (fun x : ℝ => (‖w‖+1/w.re+π) + |x|) nu := by
    have := moment_int 1
    simp only [pow_one] at this
    exact (integrable_const _).add this
  refine g.mono' (log_cont hw).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have := log_bound hw (re_le_norm_shift w x)
  have := norm_shift_le w x
  linarith

theorem L_deriv {w : ℂ} (hw : 0 < w.re) : HasDerivAt L (T w) w := by
  have near (z : ℂ) (hz : z ∈ Metric.ball w (w.re/2)) : w.re/2 < z.re := by
    have := (Complex.abs_re_le_norm (z-w)).trans_lt (by rwa [Metric.mem_ball,dist_eq_norm] at hz)
    rw [Complex.sub_re] at this
    have := (abs_lt.mp this).1; linarith
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=nu)
    (F:=fun z (x:ℝ) => Complex.log (z+Complex.I*x)) (F':=fun z (x:ℝ) => 1/(z+Complex.I*x))
    (bound:=fun _ => 2/w.re) (half_pos hw) ?_ (log_int hw) (T_int hw).aestronglyMeasurable ?_
    (integrable_const _) ?_).2
  · filter_upwards [Metric.ball_mem_nhds w (half_pos hw)] with z hz
    exact (log_cont (by have := near z hz; linarith)).aestronglyMeasurable
  · refine Eventually.of_forall fun x z hz => ?_
    have h := near z hz
    refine (inv_bound (by linarith : 0 < z.re) x).trans ?_
    rw [div_le_div_iff₀ (by linarith) hw]; linarith
  · refine Eventually.of_forall fun x z hz => ?_
    have h := near z hz
    have := ((hasDerivAt_id z).add_const (Complex.I*(x:ℂ))).clog
      (slit_shift (w:=z) (by linarith) x)
    simpa using this

theorem open_right (a : ℝ) : IsOpen {w : ℂ | a < w.re} := isOpen_lt continuous_const Complex.continuous_re
theorem conv_right (a : ℝ) : Convex ℝ {w : ℂ | a < w.re} := convex_halfSpace_re_gt a

theorem L_lip {a : ℝ} (ha : 0 < a) {u v : ℂ} (hu : a < u.re) (hv : a < v.re) :
    ‖L u - L v‖ ≤ 1/a*‖u-v‖ := by
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜:=ℂ) (s:={w : ℂ | a < w.re})
    (fun w hw => (L_deriv (ha.trans hw)).hasDerivWithinAt) (fun w hw => ?_) (conv_right a) hv hu
  exact (T_bound (ha.trans hw)).trans (one_div_le_one_div_of_le ha (le_of_lt hw))

theorem half_ne {w : ℂ} (hw : -(1/2) < w.re) : w+1/2 ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this; linarith

theorem inv_deriv {w : ℂ} (hw : w+1/2 ≠ 0) :
    HasDerivAt (fun w : ℂ => 1/(w+1/2)) (-(1/(w+1/2)^2)) w := by
  have := ((hasDerivAt_id w).add_const (1/2:ℂ)).inv hw
  convert this using 1
  · funext z; simp
  · simp [neg_div]

/-- The difference equation. -/
theorem L_step {w : ℂ} (hw : 0 < w.re) : L (w+1) - L w = 1/(w+1/2) := by
  have key : ∀ z ∈ {w : ℂ | 0 < w.re}, HasDerivAt (fun w => L (w+1) - L w - 1/(w+1/2)) 0 z := by
    intro z hz
    have hz : 0 < z.re := hz
    have a := (L_deriv (w:=z+1) (by simp; linarith)).comp_add_const z 1
    have b := (a.sub (L_deriv hz)).sub (inv_deriv (half_ne (by linarith : -(1/2) < z.re)))
    convert b using 1
    rw [← T_step hz]; simp
  have const (z : ℂ) (hz : 0 < z.re) : L (w+1) - L w - 1/(w+1/2) = L (z+1) - L z - 1/(z+1/2) :=
    (open_right 0).is_const_of_deriv_eq_zero (conv_right 0).isPreconnected
      (fun z hz => (key z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (key z hz).deriv) hw hz
  set c := L (w+1) - L w - 1/(w+1/2)
  have bd (n : ℕ) : ‖c‖ ≤ 2/((n:ℝ)+1) := by
    have np : (0:ℝ) < n+1 := by positivity
    have hr : (((n:ℂ)+2)).re = n+2 := by simp
    have hz : 0 < ((n:ℂ)+2).re := by rw [hr]; positivity
    rw [const _ hz]
    have h1 := L_lip (a:=n+1) np (u:=(n:ℂ)+2+1) (v:=(n:ℂ)+2) (by simp) (by rw [hr]; linarith)
    rw [add_sub_cancel_left,norm_one,mul_one] at h1
    have h2 : ‖1/((n:ℂ)+2+1/2)‖ ≤ 1/((n:ℝ)+1) := by
      rw [norm_div,norm_one]
      apply one_div_le_one_div_of_le np
      have := Complex.re_le_norm ((n:ℂ)+2+1/2)
      simp at this; linarith
    refine (norm_sub_le _ _).trans ?_
    have : 2/((n:ℝ)+1) = 1/((n:ℝ)+1)+1/((n:ℝ)+1) := by ring
    linarith
  have lim : Tendsto (fun n : ℕ => 2/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have c0 : c = 0 := norm_le_zero_iff.mp (ge_of_tendsto' lim bd)
  exact sub_eq_zero.mp c0

theorem Psi_eq {w : ℂ} (hw : 0 < w.re) : Psi w = L w := by
  unfold Psi; rw [← L_step hw]; ring

theorem Psi_step {w : ℂ} (hw : -1 < w.re) : Psi w = Psi (w+1) - 1/(w+1/2) := by
  rw [Psi_eq (w:=w+1) (by simp; linarith)]; rfl

/-- The derivative. -/
def D (w : ℂ) : ℂ := T (w+1) + 1/(w+1/2)^2

theorem Psi_deriv {w : ℂ} (hw : -1 < w.re) (h : w+1/2 ≠ 0) : HasDerivAt Psi (D w) w := by
  have a := (L_deriv (w:=w+1) (by simp; linarith)).comp_add_const w 1
  have b := a.sub (inv_deriv h)
  convert b using 1
  unfold D; ring

theorem D_step {w : ℂ} (hw : -1 < w.re) : D w = D (w+1) + 1/(w+1/2)^2 := by
  unfold D
  have := T_step (w:=w+1) (by simp; linarith)
  rw [show T (w+1) = T (w+1+1) + 1/(w+1+1/2)^2 by rw [← this]; ring]

theorem im_inv (w : ℂ) : (1/w).im = -w.im/(w.re^2+w.im^2) := by
  rw [one_div,Complex.inv_im,Complex.normSq_apply]; ring_nf

theorem im_inv_sq {w : ℂ} (hw : 0 < w.im) :
    (1/w^2).im = -(2*w.im*w.re)/(w.re^2+w.im^2)^2 := by
  rw [one_div,Complex.inv_im,Complex.normSq_apply,sq w,Complex.mul_im,Complex.mul_re]
  have : w.re^2+w.im^2 ≠ 0 := by positivity
  rw [show (w.re*w.re-w.im*w.im)*(w.re*w.re-w.im*w.im)+(w.re*w.im+w.im*w.re)*(w.re*w.im+w.im*w.re) =
    (w.re^2+w.im^2)^2 by ring]
  ring

theorem L_conj {w : ℂ} (hw : 0 < w.re) : L (starRingEnd ℂ w) = starRingEnd ℂ (L w) := by
  unfold L
  rw [← integral_conj,← nu_symm (log_cont (w:=starRingEnd ℂ w) (by simpa using hw))]
  congr 1; funext x
  rw [← Complex.log_conj _ (Complex.slitPlane_arg_ne_pi (slit_shift hw x))]
  congr 1; simp

theorem L_real {r : ℝ} (hr : 0 < r) : (L r).im = 0 := by
  have := L_conj (w:=r) (by simpa using hr)
  rw [Complex.conj_ofReal] at this
  exact Complex.conj_eq_iff_im.mp this.symm

theorem Psi_real {r : ℝ} (hr : -(1/2) < r) : (Psi r).im = 0 := by
  unfold Psi
  rw [show (r:ℂ)+1 = ((r+1:ℝ):ℂ) by push_cast; ring,show (r:ℂ)+1/2 = ((r+1/2:ℝ):ℂ) by push_cast; ring,
    Complex.sub_im,L_real (by linarith),im_inv]
  simp

theorem im_L_small {w : ℂ} (hw : 0 < w.re) : |(L w).im| ≤ 2/w.re*|w.im| := by
  have h := L_lip (a:=w.re/2) (half_pos hw) (u:=w) (v:=(w.re:ℂ)) (by linarith) (by simp; linarith)
  have e : w - (w.re:ℂ) = Complex.I*w.im := by
    apply Complex.ext <;> simp
  rw [e] at h
  have i := (Complex.abs_im_le_norm (L w - L w.re)).trans h
  rw [Complex.sub_im,L_real hw,sub_zero] at i
  calc _ ≤ _ := i
    _ = _ := by simp

/-- The imaginary part as a sum and a remainder. -/
theorem im_Psi_sum {w : ℂ} (hw : -1 < w.re) (N : ℕ) : (Psi w).im = (Psi (w+N)).im +
    ∑ k ∈ Finset.range N, w.im/((w.re+1/2+k)^2+w.im^2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ih,Finset.sum_range_succ,Psi_step (w:=w+N) (by simp; linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]),
      Complex.sub_im,im_inv]
    have e1 : (w+(N:ℂ)+1/2).re = w.re+1/2+N := by simp; ring
    have e2 : (w+(N:ℂ)+1/2).im = w.im := by simp
    rw [e1,e2]
    push_cast
    rw [show w+((N:ℂ)+1) = w+N+1 by ring]
    ring

theorem D_im_sum {w : ℂ} (hw : -1 < w.re) (hy : 0 < w.im) (N : ℕ) : (D w).im = (D (w+N)).im -
    ∑ k ∈ Finset.range N, 2*w.im*(w.re+1/2+k)/((w.re+1/2+k)^2+w.im^2)^2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e1 : (w+(N:ℂ)+1/2).re = w.re+1/2+N := by simp; ring
    have e2 : (w+(N:ℂ)+1/2).im = w.im := by simp
    rw [ih,Finset.sum_range_succ,D_step (w:=w+N) (by simp; linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]),
      Complex.add_im,im_inv_sq (by rw [e2]; exact hy)]
    rw [e1,e2]
    push_cast
    rw [show w+((N:ℂ)+1) = w+N+1 by ring]
    ring

theorem nat_lim (a : ℝ) : Tendsto (fun N : ℕ => a/((N:ℝ)+1)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

/-- The imaginary part decreases to the right, with a bound for the rate. -/
theorem D_im_le {w : ℂ} (hw : -(1/2) ≤ w.re) (hy : 0 < w.im) (m : ℕ) :
    (D w).im ≤ -(2*w.im*(w.re+1/2+m)/((w.re+1/2+m)^2+w.im^2)^2) := by
  have pos (k : ℕ) : 0 ≤ 2*w.im*(w.re+1/2+k)/((w.re+1/2+k)^2+w.im^2)^2 := by
    have : 0 ≤ w.re+1/2+k := by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    positivity
  have bd : ∀ᶠ N : ℕ in atTop, (D w).im +
      2*w.im*(w.re+1/2+m)/((w.re+1/2+m)^2+w.im^2)^2 ≤ 4/((N:ℝ)+1) := by
    filter_upwards [eventually_gt_atTop m,eventually_ge_atTop 2] with N hN h2
    have s := Finset.single_le_sum (fun k _ => pos k) (Finset.mem_range.mpr hN)
    rw [D_im_sum (by linarith) hy N]
    have np : (2:ℝ) ≤ N := by exact_mod_cast h2
    have r : (w+(N:ℂ)+1).re = w.re+N+1 := by simp
    have t : (D (w+N)).im ≤ 4/((N:ℝ)+1) := by
      refine (Complex.im_le_norm _).trans ?_
      unfold D
      refine (norm_add_le _ _).trans ?_
      have t1 := T_bound (w:=w+(N:ℂ)+1) (by rw [r]; linarith)
      rw [r] at t1
      have t2 : ‖1/(w+(N:ℂ)+1/2)^2‖ ≤ 2/((N:ℝ)+1) := by
        rw [norm_div,norm_one,norm_pow]
        have : (N:ℝ) ≤ ‖w+(N:ℂ)+1/2‖ := by
          have := Complex.re_le_norm (w+(N:ℂ)+1/2)
          simp at this; linarith
        have : 0 < ‖w+(N:ℂ)+1/2‖ := by linarith
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have t3 : 1/(w.re+N+1) ≤ 2/((N:ℝ)+1) := by
        rw [div_le_div_iff₀ (by linarith) (by positivity)]; linarith
      have : 4/((N:ℝ)+1) = 2/((N:ℝ)+1)+2/((N:ℝ)+1) := by ring
      linarith
    linarith
  have := ge_of_tendsto (nat_lim 4) bd
  linarith

/-- On the imaginary axis the imaginary part is below `π/2`. -/
theorem im_axis {y : ℝ} (hy : 0 < y) : (Psi (y*Complex.I)).im < π/2 := by
  have p := Real.pi_pos
  have m := left_mass y
  have le : (Psi (y*Complex.I)).im ≤ π/2*(1-(nu (Iic (-y))).toReal) := by
    have cont : ContinuousAt Psi (y*Complex.I) :=
      (Psi_deriv (by simp) (half_ne (by simp))).continuousAt
    have path : Tendsto (fun ε : ℝ => ((ε:ℂ)+y*Complex.I)) (𝓝[>] 0) (𝓝 (y*Complex.I)) := by
      have : Continuous fun ε : ℝ => ((ε:ℂ)+y*Complex.I) := by fun_prop
      have := this.tendsto 0
      simp only [Complex.ofReal_zero,zero_add] at this
      exact this.mono_left nhdsWithin_le_nhds
    have lim := (Complex.continuous_im.tendsto _).comp (cont.tendsto.comp path)
    refine le_of_tendsto lim ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε : 0 < ε := hε
    have hr : 0 < ((ε:ℂ)+y*Complex.I).re := by simp; exact hε
    simp only [Function.comp]
    rw [Psi_eq hr]
    unfold L
    have i := log_int hr
    rw [← Complex.imCLM_apply,← ContinuousLinearMap.integral_comp_comm _ i]
    have ii : Integrable (fun x : ℝ => Complex.imCLM (Complex.log ((ε:ℂ)+y*Complex.I+Complex.I*x))) nu :=
      Complex.imCLM.integrable_comp i
    have g : Integrable (indicator (Iic (-y))ᶜ fun _ : ℝ => π/2) nu :=
      (integrable_const _).indicator measurableSet_Iic.compl
    refine (integral_mono ii g fun x => ?_).trans_eq ?_
    · beta_reduce
      rw [Complex.imCLM_apply,Complex.log_im]
      have re0 : 0 ≤ ((ε:ℂ)+y*Complex.I+Complex.I*x).re := by rw [re_shift]; exact hr.le
      by_cases h : x ∈ (Iic (-y))ᶜ
      · rw [indicator_of_mem h]
        exact Complex.arg_le_pi_div_two_iff.mpr (Or.inl re0)
      · rw [indicator_of_not_mem h]
        have h : x ≤ -y := not_not.mp h
        rcases h.lt_or_eq with h|h
        · refine (Complex.arg_neg_iff.mpr ?_).le
          rw [im_shift]; simp; linarith
        · refine (Complex.arg_eq_zero_iff.mpr ⟨re0,?_⟩).le
          rw [im_shift]; simp; linarith
    · rw [integral_indicator measurableSet_Iic.compl,integral_const,Measure.real,Measure.restrict_apply_univ,
        prob_compl_eq_one_sub measurableSet_Iic,ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
        smul_eq_mul]
      simp; ring
  nlinarith

theorem arctan_step {y t : ℝ} (hy : 0 < y) (ht : 0 ≤ t) :
    Real.arctan ((t+1)/y) - Real.arctan (t/y) ≤ y/(t^2+y^2) := by
  have d (s : ℝ) : HasDerivAt (fun s => Real.arctan (s/y)) (y/(s^2+y^2)) s := by
    have := ((hasDerivAt_id s).div_const y).arctan
    convert this using 1
    simp only [id]; field_simp; ring
  have := (convex_Icc t (t+1)).image_sub_le_mul_sub_of_deriv_le
    (fun s _ => (d s).continuousAt.continuousWithinAt)
    (fun s _ => (d s).differentiableAt.differentiableWithinAt) (C:=y/(t^2+y^2)) (fun s hs => by
      rw [(d s).deriv]
      rw [interior_Icc] at hs
      have := hs.1
      gcongr) t (left_mem_Icc.mpr (by linarith)) (t+1) (right_mem_Icc.mpr (by linarith)) (by linarith)
  simpa using this

/-- On the left boundary the imaginary part is above `π/2`. -/
theorem im_left {y : ℝ} (hy : 0 < y) : π/2 < (Psi (-(1/2)+y*Complex.I)).im := by
  set w : ℂ := -(1/2)+y*Complex.I
  have wr : w.re = -(1/2) := by simp [w]
  have wi : w.im = y := by simp [w]
  have a1 : Real.arctan (1/y) < 1/y := by
    have q : 0 < Real.arctan (1/y) := by
      rw [← Real.arctan_zero]; exact Real.arctan_strictMono (by positivity)
    have := Real.lt_tan q (Real.arctan_lt_pi_div_two _)
    rwa [Real.tan_arctan] at this
  have sm (N : ℕ) : 1/y + (Real.arctan (((N:ℝ)+1)/y) - Real.arctan (1/y)) ≤
      ∑ k ∈ Finset.range (N+1), w.im/((w.re+1/2+k)^2+w.im^2) := by
    rw [wr,wi]
    induction N with
    | zero =>
      simp
      rw [sq,← div_div,div_self hy.ne',one_div]
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have := arctan_step hy (show (0:ℝ) ≤ (N:ℝ)+1 by positivity)
      push_cast
      rw [show -(1/2)+1/2+((N:ℝ)+1) = N+1 by ring]
      linarith
  have bd (N : ℕ) : 1/y + (Real.arctan (((N:ℝ)+1)/y) - Real.arctan (1/y)) - (4*y)/((N:ℝ)+1) ≤
      (Psi w).im := by
    rw [im_Psi_sum (by rw [wr]; norm_num) (N+1)]
    have r : (w+((N+1:ℕ):ℂ)).re = N+1/2 := by simp [w]; ring
    have i : (w+((N+1:ℕ):ℂ)).im = y := by simp [w]
    have r0 : 0 < (w+((N+1:ℕ):ℂ)).re := by rw [r]; positivity
    have h := im_L_small r0
    rw [← Psi_eq r0,r,i,abs_of_pos hy] at h
    have h2 := (abs_le.mp h).1
    have h3 : 2/((N:ℝ)+1/2)*y ≤ (4*y)/((N:ℝ)+1) := by
      rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
    linarith [sm N]
  have lim : Tendsto (fun N : ℕ => 1/y + (Real.arctan (((N:ℝ)+1)/y) - Real.arctan (1/y)) -
      (4*y)/((N:ℝ)+1)) atTop (𝓝 (1/y+(π/2-Real.arctan (1/y))-0)) := by
    have t : Tendsto (fun N : ℕ => ((N:ℝ)+1)/y) atTop atTop :=
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_div_const hy
    have := (Real.tendsto_arctan_atTop.comp t).mono_right nhdsWithin_le_nhds
    exact ((this.sub_const _).const_add _).sub (nat_lim _)
  have := le_of_tendsto' lim bd
  linarith

end SignLaws.Shape
