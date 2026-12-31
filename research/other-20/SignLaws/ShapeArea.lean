import SignLaws.ShapeSign
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals

/-!
# The moments of the limit shape

The limit shape of a uniform random partition is the region `0 < x`, `0 < y < edgeFn x`. Its content
moments are the moments of the logistic law, up to explicit factors.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Real
namespace SignLaws.Shape

/-- The constant `π/√6`. -/
def al : ℝ := π/√6

theorem al_pos : 0 < al := by unfold al; positivity

/-- The boundary of the limit shape: `e^(-αx) + e^(-αy) = 1`. -/
def edgeFn (t : ℝ) : ℝ := -Real.log (1-Real.exp (-(al*t)))/al

/-- The content moments of the limit shape, `(j-1) ∬ (x-y)^(j-2)`. -/
def mom (j : ℕ) : ℝ := (j-1)*∫ t in Ioi (0:ℝ), ∫ u in (0:ℝ)..edgeFn t, (t-u)^(j-2)

/-- The logit. -/
def sl (u : ℝ) : ℝ := Real.log u - Real.log (1-u)

theorem lx_sl {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) : lx u = sl u/(2*π) := by
  unfold lx sl; rw [Real.log_div hu.1.ne' (by linarith [hu.2])]

theorem small_log (m : ℕ) : Tendsto (fun u : ℝ => u*|Real.log u|^m) (𝓝[>] 0) (𝓝 0) := by
  have h := (Real.isLittleO_pow_log_id_atTop (n:=m)).tendsto_div_nhds_zero.comp
    (tendsto_inv_nhdsGT_zero (𝕜:=ℝ))
  have h := h.norm
  rw [norm_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu : 0 < u := hu
  simp only [Function.comp,id,Real.log_inv,Real.norm_eq_abs]
  rw [abs_div,abs_pow,abs_neg,abs_of_pos (inv_pos.mpr hu),div_inv_eq_mul,mul_comm]

theorem sl_le {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) : |sl u| ≤ |Real.log u|+|Real.log (1-u)| :=
  abs_sub _ _

theorem sl_left {u : ℝ} (h0 : 0 < u) (h1 : u ≤ 1/2) : |sl u| ≤ 2*|Real.log u| := by
  have := sl_le (u:=u) ⟨h0,by linarith⟩
  have k : |Real.log (1-u)| ≤ |Real.log u| := by
    rw [abs_of_nonpos (Real.log_nonpos (by linarith) (by linarith)),
      abs_of_nonpos (Real.log_nonpos h0.le (by linarith))]
    exact neg_le_neg (Real.log_le_log h0 (by linarith))
  linarith

theorem sl_right {u : ℝ} (h0 : 1/2 ≤ u) (h1 : u < 1) : |sl u| ≤ 2*|Real.log (1-u)| := by
  have := sl_left (u:=1-u) (by linarith) (by linarith)
  have e : sl (1-u) = -sl u := by unfold sl; rw [sub_sub_cancel]; ring
  rwa [e,abs_neg] at this

theorem log_right {u : ℝ} (h0 : 1/2 ≤ u) (h1 : u < 1) : |Real.log u| ≤ 2*(1-u) := by
  have u0 : 0 < u := by linarith
  rw [abs_of_nonpos (Real.log_nonpos u0.le h1.le)]
  have := Real.one_sub_inv_le_log_of_pos u0
  have k : u⁻¹ ≤ 1+2*(1-u) := by
    rw [inv_le_iff_one_le_mul₀ u0]; nlinarith
  linarith

theorem real_pow_diff {a b R : ℝ} (ha : |a| ≤ R) (hb : |b| ≤ R) (n : ℕ) :
    |a^n-b^n| ≤ n*R^(n-1)*|a-b| := by
  have := pow_diff (a:=(a:ℂ)) (b:=(b:ℂ)) (R:=R) (by simpa using ha) (by simpa using hb) n
  rw [← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_sub,← Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real] at this
  exact this

/-- The antiderivative. -/
def anti (n : ℕ) (u : ℝ) : ℝ := ((-Real.log (1-u))^(n+1) - u*(sl u)^(n+1))/(n+1)

theorem anti_left (n : ℕ) : Tendsto (anti n) (𝓝[>] 0) (𝓝 0) := by
  have a : Tendsto (fun u : ℝ => (-Real.log (1-u))^(n+1)) (𝓝[>] 0) (𝓝 0) := by
    have c : ContinuousAt (fun u : ℝ => (-Real.log (1-u))^(n+1)) 0 := by
      have : (1:ℝ)-0 ≠ 0 := by norm_num
      fun_prop (disch := assumption)
    have := c.tendsto
    simp only [sub_zero,Real.log_one,neg_zero,ne_eq,Nat.add_eq_zero,one_ne_zero,and_false,
      not_false_eq_true,zero_pow] at this
    exact this.mono_left nhdsWithin_le_nhds
  have b : Tendsto (fun u : ℝ => u*(sl u)^(n+1)) (𝓝[>] 0) (𝓝 0) := by
    have l := (small_log (n+1)).const_mul ((2:ℝ)^(n+1))
    rw [mul_zero] at l
    refine squeeze_zero_norm' ?_ l
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num)] with u hu
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos hu.1,abs_pow]
    calc _ ≤ u*(2*|Real.log u|)^(n+1) := by gcongr; exacts [hu.1.le,sl_left hu.1 hu.2.le]
      _ = _ := by ring
  have := (a.sub b).div_const ((n:ℝ)+1)
  simpa [anti] using this

theorem anti_right (n : ℕ) : Tendsto (anti n) (𝓝[<] 1) (𝓝 0) := by
  have fl : Tendsto (fun u : ℝ => 1-u) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have : ContinuousAt (fun u : ℝ => 1-u) 1 := by fun_prop
      have := this.tendsto
      simp only [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      have : u < 1 := hu
      show 0 < 1-u
      linarith
  have l1 := ((small_log n).comp fl).const_mul ((n+1)*2^n*2:ℝ)
  have l2 := ((small_log (n+1)).comp fl).const_mul ((2:ℝ)^(n+1))
  have l := l1.add l2
  rw [mul_zero,mul_zero,add_zero] at l
  have g : Tendsto (fun u : ℝ => (-Real.log (1-u))^(n+1) - u*(sl u)^(n+1)) (𝓝[<] 1) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ l
    filter_upwards [Ioo_mem_nhdsLT (show (1/2:ℝ) < 1 by norm_num)] with u hu
    have s := sl_right hu.1.le hu.2
    have g := log_right hu.1.le hu.2
    have u1 : 0 < 1-u := by linarith [hu.2]
    have a0 := abs_nonneg (Real.log (1-u))
    have d := real_pow_diff (a:=-Real.log (1-u)) (b:=sl u) (R:=2*|Real.log (1-u)|)
      (by rw [abs_neg]; linarith) s (n+1)
    have e : -Real.log (1-u) - sl u = -Real.log u := by unfold sl; ring
    rw [e,abs_neg,Nat.add_sub_cancel] at d
    have q : (-Real.log (1-u))^(n+1) - u*(sl u)^(n+1) =
        ((-Real.log (1-u))^(n+1) - (sl u)^(n+1)) + (1-u)*(sl u)^(n+1) := by ring
    rw [q,Real.norm_eq_abs]
    refine (abs_add _ _).trans ?_
    simp only [Function.comp]
    apply add_le_add
    · refine d.trans ?_
      calc _ ≤ ((n+1:ℕ):ℝ)*(2*|Real.log (1-u)|)^n*(2*(1-u)) := by gcongr
        _ = _ := by push_cast; ring
    · rw [abs_mul,abs_of_pos u1,abs_pow]
      calc _ ≤ (1-u)*(2*|Real.log (1-u)|)^(n+1) := by gcongr
        _ = _ := by ring
  have := g.div_const ((n:ℝ)+1)
  rw [zero_div] at this
  exact this

theorem anti_deriv (n : ℕ) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) : HasDerivAt (anti n)
    ((1-u)⁻¹*((-Real.log (1-u))^n - (sl u)^n) - (sl u)^(n+1)/(n+1)) u := by
  have u0 := hu.1.ne'
  have u1 : 1-u ≠ 0 := by linarith [hu.2]
  have n0 : ((n:ℝ)+1) ≠ 0 := by positivity
  have a : HasDerivAt (fun u : ℝ => Real.log (1-u)) (-1/(1-u)) u :=
    ((hasDerivAt_id u).const_sub 1).log u1
  have b : HasDerivAt sl (u⁻¹ - -1/(1-u)) u := (Real.hasDerivAt_log u0).sub a
  have c := ((a.neg.pow (n+1)).sub ((hasDerivAt_id u).mul (b.pow (n+1)))).div_const ((n:ℝ)+1)
  convert c using 1
  simp only [id,Nat.add_sub_cancel]
  push_cast
  generalize sl u = s
  generalize Real.log (1-u) = l
  field_simp
  ring

theorem sl_int (m : ℕ) : IntegrableOn (fun u => |sl u|^m) (Ioo (0:ℝ) 1) := by
  have h := (nu_integrable (by fun_prop : Continuous fun x : ℝ => |x|^m).aestronglyMeasurable).mp
    (moment_int m)
  refine IntegrableOn.congr_fun (h.const_mul ((2*π)^m)) (fun u hu => ?_) measurableSet_Ioo
  have p := Real.pi_pos
  beta_reduce
  rw [lx_sl hu,abs_div,abs_of_pos (by positivity : 0 < 2*π),div_pow,mul_div_cancel₀ _ (by positivity)]

theorem sl_meas : Measurable sl := by unfold sl; fun_prop

theorem sl_int' (m : ℕ) : IntegrableOn (fun u => (sl u)^m) (Ioo (0:ℝ) 1) :=
  (sl_int m).mono' (sl_meas.pow_const m).aestronglyMeasurable
    (Eventually.of_forall fun u => by rw [Real.norm_eq_abs,abs_pow])

theorem diff_int (n : ℕ) : IntegrableOn
    (fun u => (1-u)⁻¹*((-Real.log (1-u))^n - (sl u)^n)) (Ioo (0:ℝ) 1) := by
  have g1 : IntegrableOn (fun u : ℝ => u^(-(2/3):ℝ)) (Ioo (0:ℝ) 1) := by
    have := intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=1) (show (-1:ℝ) < -(2/3) by norm_num)
    rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at this
  have lg (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : -Real.log (1-u) ≤ |sl u|+1 := by
    rcases le_total u (1/2) with h|h
    · have := Real.one_sub_inv_le_log_of_pos (show 0 < 1-u by linarith [hu.2])
      have k : (1-u)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) two_pos]; linarith
      linarith [abs_nonneg (sl u)]
    · have := log_right h hu.2
      have e : -Real.log (1-u) = sl u - Real.log u := by unfold sl; ring
      rw [e]
      linarith [le_abs_self (sl u),neg_abs_le (Real.log u)]
  have g2 : IntegrableOn (fun u => 3*n*(u^(-(2/3):ℝ) + ((2:ℝ)^(2*(n-1))*(|sl u|^(2*(n-1))+1)))) (Ioo (0:ℝ) 1) :=
    (g1.add (((sl_int _).add (integrableOn_const.mpr (Or.inr (by simp)))).const_mul _)).const_mul _
  have ms : Measurable fun u => (1-u)⁻¹*((-Real.log (1-u))^n - (sl u)^n) :=
    (by fun_prop : Measurable fun u : ℝ => (1-u)⁻¹).mul
      ((by fun_prop : Measurable fun u : ℝ => (-Real.log (1-u))^n).sub (sl_meas.pow_const n))
  refine g2.mono' ms.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have u0 := hu.1
  have u1 : 0 < 1-u := by linarith [hu.2]
  have l0 : 0 ≤ -Real.log (1-u) := by
    have := Real.log_nonpos u1.le (by linarith); linarith
  have d := real_pow_diff (a:=-Real.log (1-u)) (b:=sl u) (R:=|sl u|+1)
    (by rw [abs_of_nonneg l0]; exact lg u hu) (by linarith) n
  have e : -Real.log (1-u) - sl u = -Real.log u := by unfold sl; ring
  rw [e,abs_neg] at d
  set r := u^(-(1/3):ℝ)
  have r0 : 0 < r := Real.rpow_pos_of_pos u0 _
  have lu : |Real.log u| ≤ 3*((1-u)*r) := by
    rw [abs_of_nonpos (Real.log_nonpos u0.le hu.2.le)]
    have h1 := Real.log_le_sub_one_of_pos r0
    rw [Real.log_rpow u0] at h1
    have h2 : 1 ≤ r := Real.one_le_rpow_of_pos_of_le_one_of_nonpos u0 hu.2.le (by norm_num)
    have h3 : u*r ≤ 1 := by
      have : u*r = u^(2/3:ℝ) := by
        unfold r
        nth_rewrite 1 [← Real.rpow_one u]
        rw [← Real.rpow_add u0]; norm_num
      rw [this]; exact Real.rpow_le_one u0.le hu.2.le (by norm_num)
    linarith
  have rr : r^2 = u^(-(2/3):ℝ) := by
    unfold r; rw [← Real.rpow_natCast,← Real.rpow_mul u0.le]; norm_num
  set q := (|sl u|+1)^(n-1)
  have q0 : 0 ≤ q := by positivity
  have qq : q^2 ≤ (2:ℝ)^(2*(n-1))*(|sl u|^(2*(n-1))+1) := by
    have m : |sl u|+1 ≤ 2*max |sl u| 1 := by linarith [le_max_left |sl u| 1,le_max_right |sl u| 1]
    calc q^2 = (|sl u|+1)^(2*(n-1)) := by unfold q; rw [← pow_mul,mul_comm]
      _ ≤ (2*max |sl u| 1)^(2*(n-1)) := by gcongr
      _ = 2^(2*(n-1))*(max |sl u| 1)^(2*(n-1)) := mul_pow _ _ _
      _ ≤ _ := by
        gcongr
        rcases max_choice |sl u| 1 with h|h <;> rw [h]
        · linarith
        · rw [one_pow]; linarith [pow_nonneg (abs_nonneg (sl u)) (2*(n-1))]
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr u1),inv_mul_le_iff₀ u1]
  refine d.trans ?_
  calc (n:ℝ)*q*|Real.log u| ≤ n*q*(3*((1-u)*r)) := by gcongr
    _ = (1-u)*(3*n*(q*r)) := by ring
    _ ≤ (1-u)*(3*n*(r^2+q^2)) := by gcongr; nlinarith [sq_nonneg (q-r)]
    _ ≤ _ := by rw [rr]; gcongr

/-- Integration by parts. -/
theorem parts (n : ℕ) : ∫ u in Ioo (0:ℝ) 1, (1-u)⁻¹*((-Real.log (1-u))^n - (sl u)^n) =
    (∫ u in Ioo (0:ℝ) 1, (sl u)^(n+1))/(n+1) := by
  have i2 := (sl_int' (n+1)).div_const ((n:ℝ)+1)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (zero_lt_one' ℝ)
    (fun u hu => anti_deriv n hu)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr ((diff_int n).sub i2))
    (anti_left n) (anti_right n)
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,sub_zero,
    integral_sub (diff_int n) i2,integral_div] at h
  linarith

theorem inner (t : ℝ) (n : ℕ) : ((n+2:ℕ)-1:ℝ)*∫ u in (0:ℝ)..edgeFn t, (t-u)^(n+2-2) =
    t^(n+1) - (t-edgeFn t)^(n+1) := by
  rw [Nat.add_sub_cancel,intervalIntegral.integral_comp_sub_left (fun x => x^n) t,integral_pow,sub_zero]
  push_cast
  have : ((n:ℝ)+1) ≠ 0 := by positivity
  field_simp; ring

/-- The moments of the shape are moments of the logistic law. -/
theorem mom_eq {j : ℕ} (hj : 2 ≤ j) : mom j = (2*π/al)^j*(∫ x : ℝ, x^j ∂nu)/j := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hj
  have a0 := al_pos
  have p := Real.pi_pos
  unfold mom
  rw [← integral_const_mul]
  simp_rw [inner]
  -- the change of variables
  set τ := fun u : ℝ => -Real.log (1-u)/al
  have dτ (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : HasDerivWithinAt τ ((1-u)⁻¹/al) (Ioo 0 1) u := by
    have := ((((hasDerivAt_id u).const_sub 1).log (show 1-u ≠ 0 by linarith [hu.2])).neg.div_const al)
    refine HasDerivAt.hasDerivWithinAt ?_
    convert this using 1
    simp [neg_div]
  have iτ (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : 1-Real.exp (-(al*τ u)) = u := by
    unfold τ
    rw [mul_div_cancel₀ _ a0.ne',neg_neg,Real.exp_log (by linarith [hu.2])]; ring
  have inj : InjOn τ (Ioo 0 1) := fun u hu v hv h => by rw [← iτ u hu,h,iτ v hv]
  have im : τ '' Ioo 0 1 = Ioi 0 := by
    ext t
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact div_pos (neg_pos.mpr (Real.log_neg (by linarith [hu.2]) (by linarith [hu.1]))) a0
    · intro ht
      have ht : 0 < t := ht
      have at0 : 0 < al*t := by positivity
      refine ⟨1-Real.exp (-(al*t)),⟨?_,?_⟩,?_⟩
      · have : Real.exp (-(al*t)) < 1 := by
          rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
        linarith
      · linarith [Real.exp_pos (-(al*t))]
      · unfold τ; beta_reduce
        rw [sub_sub_cancel,Real.log_exp]; field_simp
  rw [← im,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo dτ inj]
  have e1 : ∀ u ∈ Ioo (0:ℝ) 1, |(1-u)⁻¹/al| • ((τ u)^(n+1) - (τ u-edgeFn (τ u))^(n+1)) =
      (al^(n+2))⁻¹*((1-u)⁻¹*((-Real.log (1-u))^(n+1) - (sl u)^(n+1))) := by
    intro u hu
    have u1 : 0 < 1-u := by linarith [hu.2]
    have ed : τ u - edgeFn (τ u) = sl u/al := by
      unfold edgeFn; rw [iτ u hu]; unfold τ sl; ring
    rw [ed,abs_of_pos (by positivity),smul_eq_mul]
    unfold τ
    beta_reduce
    rw [div_pow,div_pow,← sub_div,pow_succ al (n+1),mul_inv,div_eq_mul_inv,div_eq_mul_inv]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo e1,integral_const_mul,parts]
  have e2 : ∫ x : ℝ, x^(n+2) ∂nu = ((2*π)^(n+2))⁻¹*∫ u in Ioo (0:ℝ) 1, (sl u)^(n+2) := by
    rw [nu_integral (by fun_prop : Continuous fun x : ℝ => x^(n+2)).aestronglyMeasurable,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    beta_reduce
    rw [lx_sl hu,div_pow]; ring
  rw [e2,show n+1+1 = n+2 by rfl]
  generalize (∫ u in Ioo (0:ℝ) 1, (sl u)^(n+2)) = I
  have : ((2*π)^(n+2)) ≠ 0 := by positivity
  rw [div_pow]
  push_cast
  field_simp; ring

end SignLaws.Shape
