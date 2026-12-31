import SignLaws.ShapePsi
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Topology.Algebra.Polynomial

/-!
# The asymptotic expansion

At infinity `Psi w - log w` has an asymptotic expansion in the powers of `1/w`. Its coefficients
are given by the moments of the logistic law.
-/
noncomputable section
open MeasureTheory Set Filter Topology Polynomial
open scoped Real
namespace SignLaws.Shape

/-- The Taylor polynomial of the logarithm at `1`. -/
def tl (J : ℕ) (z : ℂ) : ℂ := Complex.logTaylor (J+1) z

theorem tl_bound (J : ℕ) (z : ℂ) (h : 1/2 ≤ ‖z‖) : ‖tl J z‖ ≤ (J+1)*(2*‖z‖)^(J+1) := by
  unfold tl Complex.logTaylor
  refine (norm_sum_le _ _).trans ?_
  have : ∀ j ∈ Finset.range (J+1), ‖(-1:ℂ)^(j+1)*z^j/j‖ ≤ (2*‖z‖)^(J+1) := by
    intro j hj
    have hj := Finset.mem_range.mp hj
    have h2 : 1 ≤ 2*‖z‖ := by linarith
    rw [norm_div,norm_mul,norm_pow,norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_natCast]
    rcases Nat.eq_zero_or_pos j with rfl|hj0
    · simp
    · have j1 : (1:ℝ) ≤ j := by exact_mod_cast hj0
      calc _ ≤ ‖z‖^j := div_le_self (by positivity) j1
        _ ≤ (2*‖z‖)^j := by gcongr; linarith [norm_nonneg z]
        _ ≤ _ := pow_le_pow_right₀ h2 (by omega)
  refine (Finset.sum_le_card_nsmul _ _ _ this).trans_eq ?_
  rw [Finset.card_range,nsmul_eq_mul]; push_cast; ring

/-- The logarithm near a point far from the origin. -/
theorem log_split {w u : ℂ} (hw : w ≠ 0) (hu : ‖u‖ ≤ 1/2) (hr : 0 < (w+w*u).re) :
    Complex.log (w+w*u) = Complex.log w + Complex.log (1+u) := by
  have ur : 0 < (1+u).re := by
    have := (Complex.abs_re_le_norm u).trans hu
    have := (abs_le.mp this).1
    simp; linarith
  have n1 : 1+u ≠ 0 := by intro h; rw [h] at ur; simp at ur
  have n2 : w+w*u ≠ 0 := by intro h; rw [h] at hr; simp at hr
  have e : Complex.exp (Complex.log (w+w*u)) = Complex.exp (Complex.log w + Complex.log (1+u)) := by
    rw [Complex.exp_add,Complex.exp_log n1,Complex.exp_log n2,Complex.exp_log hw]; ring
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp e
  have p := Real.pi_pos
  have im := congrArg Complex.im hn
  rw [Complex.add_im,Complex.add_im,Complex.log_im,Complex.log_im,Complex.log_im] at im
  have e2 : ((n:ℂ)*(2*π*Complex.I)).im = n*(2*π) := by
    rw [show (n:ℂ)*(2*π*Complex.I) = ((n*(2*π):ℝ):ℂ)*Complex.I by push_cast; ring]
    rw [Complex.im_ofReal_mul,Complex.I_im,mul_one]
  rw [e2] at im
  have a1 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hr))
  have a2 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl ur))
  have a3 := Complex.arg_le_pi w
  have a4 := Complex.neg_pi_lt_arg w
  have n0 : n = 0 := by
    have h1 : (n:ℝ) < 1 := by nlinarith [a1.1,a1.2,a2.1,a2.2]
    have h2 : (-1:ℝ) < n := by nlinarith [a1.1,a1.2,a2.1,a2.2]
    have h1 : n < 1 := by exact_mod_cast h1
    have h2 : -1 < n := by exact_mod_cast h2
    omega
  rw [hn,n0]; simp

/-- The pointwise estimate. -/
theorem log_taylor (J : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (w a : ℂ), 2 ≤ ‖w‖ → 1/2 ≤ (w+a).re →
    ‖Complex.log (w+a) - Complex.log w - tl J (a/w)‖ ≤ C*(1+‖a‖)^(J+2)/‖w‖^(J+1) := by
  have p := Real.pi_pos
  refine ⟨2+(2*(5+(2+2*(2+π)))+(J+1))*2^(J+1),by positivity,fun w a hw hr => ?_⟩
  have w0 : (0:ℝ) < ‖w‖ := by linarith
  have wn : w ≠ 0 := norm_pos_iff.mp w0
  have nu' : ‖a/w‖ = ‖a‖/‖w‖ := norm_div _ _
  have a0 := norm_nonneg a
  have A1 : 1 ≤ 1+‖a‖ := by linarith
  have wa : w+w*(a/w) = w+a := by rw [mul_div_cancel₀ _ wn]
  by_cases h : ‖a/w‖ ≤ 1/2
  · have s := log_split wn h (by rw [wa]; linarith)
    rw [wa] at s
    rw [s,add_sub_cancel_left]
    refine (Complex.norm_log_sub_logTaylor_le J (by linarith)).trans ?_
    have k : (1-‖a/w‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    calc _ ≤ ‖a/w‖^(J+1)*2/1 := by
          apply div_le_div₀ (by positivity) _ one_pos (by linarith [(Nat.cast_nonneg J : (0:ℝ) ≤ J)])
          exact mul_le_mul_of_nonneg_left k (by positivity)
      _ = 2*‖a‖^(J+1)/‖w‖^(J+1) := by rw [nu',div_pow]; ring
      _ ≤ _ := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          have q : ‖a‖^(J+1) ≤ (1+‖a‖)^(J+2) :=
            (pow_le_pow_left₀ a0 (by linarith) _).trans (pow_le_pow_right₀ A1 (by omega))
          apply mul_le_mul _ q (by positivity) (by positivity)
          have : 0 ≤ (2*(5+(2+2*(2+π)))+((J:ℝ)+1))*2^(J+1) := by positivity
          linarith
  · push_neg at h
    set r := 2*‖a/w‖
    have r1 : 1 ≤ r := by unfold r; linarith
    have wa2 : ‖w‖ ≤ 2*(1+‖a‖) := by
      rw [nu',lt_div_iff₀ w0] at h; linarith
    have b1 := log_bound (z:=w+a) (a:=1/2) (by norm_num) (hr.trans (Complex.re_le_norm _))
    have b2 := log_bound (z:=w) (a:=1) one_pos (by linarith)
    have b3 := tl_bound J (a/w) h.le
    have b4 := norm_add_le w a
    have b5 : ‖Complex.log (w+a) - Complex.log w - tl J (a/w)‖ ≤
        ‖Complex.log (w+a)‖+‖Complex.log w‖+‖tl J (a/w)‖ :=
      (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    norm_num at b1 b2
    have c1 : ‖Complex.log (w+a)‖+‖Complex.log w‖ ≤ (5+(2+2*(2+π)))*(1+‖a‖) := by nlinarith
    have rp : 1 ≤ r^(J+1) := one_le_pow₀ r1
    have rp2 : r^(J+1) ≤ 2^(J+1)*((1+‖a‖)^(J+1)/‖w‖^(J+1)) := by
      unfold r
      rw [nu',mul_pow,div_pow]
      gcongr; linarith
    have g0 : 0 ≤ (1+‖a‖)^(J+1)/‖w‖^(J+1) := by positivity
    calc _ ≤ (5+(2+2*(2+π)))*(1+‖a‖)*r^(J+1) + (J+1)*r^(J+1)*(1+‖a‖) := by
          have c0 : 0 ≤ (5+(2+2*(2+π)))*(1+‖a‖) := by positivity
          have d1 := le_mul_of_one_le_right c0 rp
          have d2 : 0 ≤ ((J:ℝ)+1)*r^(J+1) := by positivity
          have d3 := le_mul_of_one_le_right d2 A1
          linarith
      _ = ((5+(2+2*(2+π)))+(J+1))*(1+‖a‖)*r^(J+1) := by ring
      _ ≤ ((5+(2+2*(2+π)))+(J+1))*(1+‖a‖)*(2^(J+1)*((1+‖a‖)^(J+1)/‖w‖^(J+1))) := by gcongr
      _ = ((5+(2+2*(2+π)))+(J+1))*2^(J+1)*(1+‖a‖)^(J+2)/‖w‖^(J+1) := by ring
      _ ≤ _ := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : 0 ≤ (5+(2+2*(2+π)))*(2:ℝ)^(J+1) := by positivity
          linarith

theorem pow_int (a : ℂ) (j : ℕ) : Integrable (fun x : ℝ => (a+Complex.I*x)^j) nu := by
  have g : Integrable (fun x : ℝ => 2^j*(‖a‖^j+|x|^j)) nu :=
    ((integrable_const _).add (moment_int j)).const_mul _
  refine g.mono' (by fun_prop : Continuous fun x : ℝ => (a+Complex.I*x)^j).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [norm_pow]
  have h := norm_shift_le a x
  calc _ ≤ (‖a‖+|x|)^j := by gcongr
    _ ≤ (2*max ‖a‖ |x|)^j := by
        gcongr; linarith [le_max_left ‖a‖ |x|,le_max_right ‖a‖ |x|]
    _ = 2^j*(max ‖a‖ |x|)^j := mul_pow _ _ _
    _ ≤ _ := by
        gcongr
        rcases max_choice ‖a‖ |x| with h|h <;> rw [h]
        · linarith [pow_nonneg (abs_nonneg x) j]
        · linarith [pow_nonneg (norm_nonneg a) j]

/-- The polynomial with the moments as coefficients. -/
def mp (J : ℕ) (a : ℂ) : ℂ[X] := ∑ j ∈ Finset.range (J+1),
  Polynomial.C ((-1)^(j+1)*(∫ x : ℝ, (a+Complex.I*x)^j ∂nu)/j)*X^j

theorem mean_log (J : ℕ) (a : ℂ) (ha : a = 0 ∨ a = 1) : ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, 2 ≤ ‖w‖ →
    1/2 ≤ (w+a).re → ‖L (w+a) - Complex.log w - (mp J a).eval (1/w)‖ ≤ C/‖w‖^(J+1) := by
  obtain ⟨C,C0,h⟩ := log_taylor J
  have an : ‖a‖ ≤ 1 := by rcases ha with rfl|rfl <;> simp
  have mi : Integrable (fun x : ℝ => (2+|x|)^(J+2)) nu := by
    have := (pow_int 2 (J+2)).norm
    have g : Integrable (fun x : ℝ => 2^(J+2)*(2^(J+2)+|x|^(J+2))) nu :=
      ((integrable_const _).add (moment_int (J+2))).const_mul _
    refine g.mono' (by fun_prop : Continuous fun x : ℝ => (2+|x|)^(J+2)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    calc _ ≤ (2*max 2 |x|)^(J+2) := by gcongr; linarith [le_max_left 2 |x|,le_max_right 2 |x|]
      _ = 2^(J+2)*(max 2 |x|)^(J+2) := mul_pow _ _ _
      _ ≤ _ := by
        gcongr
        rcases max_choice 2 |x| with h|h <;> rw [h]
        · linarith [pow_nonneg (abs_nonneg x) (J+2)]
        · linarith [pow_nonneg (zero_le_two (α:=ℝ)) (J+2)]
  set I := ∫ x : ℝ, (2+|x|)^(J+2) ∂nu
  have I0 : 0 ≤ I := integral_nonneg fun x => by positivity
  refine ⟨C*I+1,by positivity,fun w hw hr => ?_⟩
  have w0 : (0:ℝ) < ‖w‖ := by linarith
  have r (x : ℝ) : 1/2 ≤ (w+(a+Complex.I*x)).re := by rw [← add_assoc,re_shift]; exact hr
  have ti : Integrable (fun x : ℝ => tl J ((a+Complex.I*x)/w)) nu := by
    unfold tl Complex.logTaylor
    refine integrable_finset_sum _ fun j _ => ?_
    have := ((pow_int a j).const_mul ((-1:ℂ)^(j+1)/w^j/j))
    refine this.congr (Eventually.of_forall fun x => ?_)
    beta_reduce; rw [div_pow]; ring
  have te : ∫ x : ℝ, tl J ((a+Complex.I*x)/w) ∂nu = (mp J a).eval (1/w) := by
    unfold tl Complex.logTaylor mp
    rw [integral_finset_sum _ fun j _ => ?_,Polynomial.eval_finset_sum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
      have : (fun x : ℝ => (-1:ℂ)^(j+1)*((a+Complex.I*x)/w)^j/j) =
          fun x : ℝ => (-1:ℂ)^(j+1)/w^j/j*(a+Complex.I*x)^j := by
        funext x; rw [div_pow]; ring
      rw [this,integral_const_mul,one_div,inv_pow]; ring
    · have := ((pow_int a j).const_mul ((-1:ℂ)^(j+1)/w^j/j))
      refine this.congr (Eventually.of_forall fun x => ?_)
      beta_reduce; rw [div_pow]; ring
  have li := log_int (w:=w+a) (by linarith)
  have e : L (w+a) - Complex.log w - (mp J a).eval (1/w) =
      ∫ x : ℝ, (Complex.log (w+(a+Complex.I*x)) - Complex.log w - tl J ((a+Complex.I*x)/w)) ∂nu := by
    have li' : Integrable (fun x : ℝ => Complex.log (w+(a+Complex.I*x))) nu := by
      simpa only [add_assoc] using li
    have i1 : Integrable (fun x : ℝ => Complex.log (w+(a+Complex.I*x)) - Complex.log w) nu :=
      li'.sub (integrable_const _)
    rw [integral_sub i1 ti,integral_sub li' (integrable_const _),te]
    unfold L
    simp only [add_assoc,integral_const]
    simp
  rw [e]
  have bd (x : ℝ) : ‖Complex.log (w+(a+Complex.I*x)) - Complex.log w - tl J ((a+Complex.I*x)/w)‖ ≤
      C/‖w‖^(J+1)*(2+|x|)^(J+2) := by
    refine (h w _ hw (r x)).trans ?_
    have : 1+‖a+Complex.I*x‖ ≤ 2+|x| := by linarith [norm_shift_le a x]
    rw [mul_div_right_comm]
    gcongr
  refine (norm_integral_le_of_norm_le (mi.const_mul _) (Eventually.of_forall bd)).trans ?_
  rw [integral_const_mul,div_mul_eq_mul_div]
  gcongr; linarith

/-- Two polynomials that agree to a high order are equal. -/
theorem poly_zero {p : ℂ[X]} {J : ℕ} (hd : p.natDegree ≤ J) {C : ℝ}
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖p.eval (t:ℂ)‖ ≤ C*t^(J+1)) : p = 0 := by
  by_contra hp
  obtain ⟨g,hg,nd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  set m := p.rootMultiplicity 0
  rw [Polynomial.C_0,sub_zero] at hg nd
  have mJ : m ≤ J := by
    have g0 : g ≠ 0 := by rintro rfl; exact nd (dvd_zero _)
    have := congrArg Polynomial.natDegree hg
    rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) g0,
      Polynomial.natDegree_X_pow] at this
    omega
  have g0 : g.eval 0 ≠ 0 := by
    intro z; exact nd (Polynomial.X_dvd_iff.mpr (by rwa [Polynomial.coeff_zero_eq_eval_zero]))
  have lim : Tendsto (fun t : ℝ => ‖g.eval (t:ℂ)‖) (𝓝[>] 0) (𝓝 ‖g.eval 0‖) := by
    have c : Continuous fun t : ℝ => ‖g.eval (t:ℂ)‖ :=
      (g.continuous.comp Complex.continuous_ofReal).norm
    have := c.tendsto 0
    simp only [Complex.ofReal_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have lim2 : Tendsto (fun t : ℝ => |C| * t) (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous fun t : ℝ => |C| * t := by fun_prop
    have := c.tendsto 0
    simp only [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have le := le_of_tendsto_of_tendsto lim lim2 (by
    filter_upwards [h,self_mem_nhdsWithin,Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t a b c
    have b : 0 < t := b
    rw [hg,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,norm_mul,norm_pow,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos b] at a
    have k : t^(J+1) ≤ t^m*t := by
      rw [← pow_succ]; exact pow_le_pow_of_le_one b.le c.2.le (by omega)
    have : t^m*‖g.eval (t:ℂ)‖ ≤ t^m*(|C| * t) := by
      calc _ ≤ C*t^(J+1) := a
        _ ≤ |C| * t^(J+1) := by gcongr; exact le_abs_self C
        _ ≤ |C| * (t^m*t) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left this (by positivity))
  exact g0 (norm_le_zero_iff.mp le)

theorem mp_degree (J : ℕ) (a : ℂ) : (mp J a).natDegree ≤ J := by
  unfold mp
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := Finset.mem_range.mp hj; omega)

/-- The expansion of the simple fraction. -/
def fr (J : ℕ) : ℂ[X] := ∑ j ∈ Finset.range J, Polynomial.C ((-(1/2))^j)*X^(j+1)

theorem fr_degree (J : ℕ) : (fr J).natDegree ≤ J := by
  unfold fr
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := Finset.mem_range.mp hj; omega)

theorem fr_exact {w : ℂ} (hw : w ≠ 0) (h : w+1/2 ≠ 0) (J : ℕ) :
    1/(w+1/2) - (fr J).eval (1/w) = (-(1/2))^J*(1/w)^J/(w+1/2) := by
  unfold fr
  rw [Polynomial.eval_finset_sum]
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ,← sub_sub,ih,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow,Polynomial.eval_X,div_sub' h,pow_succ (-(1/2):ℂ) J]
    congr 1
    have : (1/w)*w = 1 := one_div_mul_cancel hw
    calc _ = (-(1/2))^J*(1/w)^J*(1-(1/w)*w-(1/2)*(1/w)) := by ring
      _ = _ := by rw [this]; ring

theorem fr_bound (J : ℕ) {w : ℂ} (hw : 2 ≤ ‖w‖) :
    ‖1/(w+1/2) - (fr J).eval (1/w)‖ ≤ 2/‖w‖^(J+1) := by
  have w0 : (0:ℝ) < ‖w‖ := by linarith
  have wn : w ≠ 0 := norm_pos_iff.mp w0
  have low : ‖w‖/2 ≤ ‖w+1/2‖ := by
    have := norm_sub_norm_le w (-(1/2))
    rw [sub_neg_eq_add,norm_neg] at this
    norm_num at this
    linarith
  have h : w+1/2 ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [fr_exact wn h,norm_div,norm_mul,norm_pow,norm_pow,norm_neg]
  have a : ‖(1/2:ℂ)‖^J ≤ 1 := pow_le_one₀ (norm_nonneg _) (by norm_num)
  have b : ‖(1/w)‖^J = 1/‖w‖^J := by rw [norm_div,norm_one,one_div,inv_pow,one_div]
  rw [b,div_le_div_iff₀ (by linarith) (by positivity)]
  have c : 0 < ‖w‖^J := by positivity
  calc _ ≤ 1*(1/‖w‖^J)*‖w‖^(J+1) := by gcongr
    _ = ‖w‖ := by rw [pow_succ]; field_simp
    _ ≤ _ := by linarith

/-- **The expansion**, uniformly to the right of the line through `-1/2`. -/
theorem Psi_expand (J : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, 2 ≤ ‖w‖ → -(1/2) ≤ w.re →
    ‖Psi w - Complex.log w - (mp J 0).eval (1/w)‖ ≤ C/‖w‖^(J+1) := by
  obtain ⟨C1,c1,h1⟩ := mean_log J 1 (Or.inr rfl)
  obtain ⟨C0,c0,h0⟩ := mean_log J 0 (Or.inl rfl)
  have b1 (w : ℂ) (hw : 2 ≤ ‖w‖) (hr : -(1/2) ≤ w.re) :
      ‖Psi w - Complex.log w - (mp J 1-fr J).eval (1/w)‖ ≤ (C1+2)/‖w‖^(J+1) := by
    have a := h1 w hw (by simp; linarith)
    have b := fr_bound J hw
    unfold Psi
    rw [Polynomial.eval_sub,show L (w+1) - 1/(w+1/2) - Complex.log w -
      ((mp J 1).eval (1/w) - (fr J).eval (1/w)) = (L (w+1) - Complex.log w - (mp J 1).eval (1/w)) -
      (1/(w+1/2) - (fr J).eval (1/w)) by ring,add_div]
    exact (norm_sub_le _ _).trans (add_le_add a b)
  have eq : mp J 1 - fr J - mp J 0 = 0 := by
    refine poly_zero (J:=J) ?_ (C:=C1+2+C0) ?_
    · exact (Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_sub_le _ _).trans
        (max_le (mp_degree _ _) (fr_degree _))) (mp_degree _ _))
    · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num)] with t ht
      have t0 := ht.1
      have r2 : 2 ≤ 1/t := by rw [le_div_iff₀ t0]; linarith [ht.2]
      have n : ‖((1/t:ℝ):ℂ)‖ = 1/t := by
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
      have a := b1 (1/t:ℝ) (by rw [n]; exact r2) (by rw [Complex.ofReal_re]; linarith)
      have b := h0 (1/t:ℝ) (by rw [n]; exact r2) (by rw [add_zero,Complex.ofReal_re]; linarith)
      rw [add_zero,← Psi_eq (by rw [Complex.ofReal_re]; positivity)] at b
      have z : 1/((1/t:ℝ):ℂ) = (t:ℂ) := by push_cast; rw [one_div_one_div]
      rw [z,n] at a b
      have q : (mp J 1 - fr J - mp J 0).eval (t:ℂ) =
          (Psi ((1/t:ℝ):ℂ) - Complex.log ((1/t:ℝ):ℂ) - (mp J 0).eval (t:ℂ)) -
          (Psi ((1/t:ℝ):ℂ) - Complex.log ((1/t:ℝ):ℂ) - (mp J 1 - fr J).eval (t:ℂ)) := by
        rw [Polynomial.eval_sub (mp J 1 - fr J)]; ring
      rw [q]
      refine (norm_sub_le _ _).trans ((add_le_add b a).trans_eq ?_)
      rw [one_div,inv_pow]; field_simp; ring
  refine ⟨C1+2,by positivity,fun w hw hr => ?_⟩
  rw [← sub_eq_zero.mp eq]; exact b1 w hw hr

end SignLaws.Shape
