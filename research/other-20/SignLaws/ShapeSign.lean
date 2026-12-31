import SignLaws.ShapePos

/-!
# The sign of the coefficient of `1/w`
-/
noncomputable section
open MeasureTheory Set Filter Topology Polynomial
open scoped Real
namespace SignLaws.Shape

theorem curve_norm {y : ℝ} (hy : 0 < y) : y ≤ ‖cv y‖ ∧ ‖cv y‖ ≤ y+1 := by
  obtain ⟨h1,h2,h3,-⟩ := cv_spec hy
  constructor
  · have := Complex.abs_im_le_norm (cv y)
    rw [h1,abs_of_pos hy] at this; exact this
  · have := Complex.norm_le_abs_re_add_abs_im (cv y)
    rw [h1,abs_of_pos hy,abs_of_neg h3] at this; linarith

theorem F_growth (K : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 2 ≤ y → ‖F K (cv y)‖ ≤ C*y^K := by
  obtain ⟨C,C0,h⟩ := F_expand K
  set B := ∑ i ∈ Finset.range (K+2), ‖(ser K (K+1)).coeff i‖
  have B0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨2^K*B+C,by positivity,fun y hy => ?_⟩
  have y0 : 0 < y := by linarith
  obtain ⟨n1,n2⟩ := curve_norm y0
  have a := h (cv y) (hy.trans n1) (cv_spec y0).2.1.le
  have w0 : 0 < ‖cv y‖ := y0.trans_le n1
  have s : ‖∑ i ∈ Finset.range (K+2), (ser K (K+1)).coeff i*(1/cv y)^i‖ ≤ B := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul,norm_pow,norm_div,norm_one]
    refine mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (by positivity) ?_)
    rw [div_le_one w0]; linarith
  have c1 : C/‖cv y‖^2 ≤ C := div_le_self C0.le (one_le_pow₀ (by linarith))
  have yk : 1 ≤ y^K := one_le_pow₀ (by linarith)
  have t := norm_sub_norm_le (F K (cv y)) ((cv y)^K*∑ i ∈ Finset.range (K+2), (ser K (K+1)).coeff i*(1/cv y)^i)
  rw [norm_mul,norm_pow] at t
  have u : ‖cv y‖^K*‖∑ i ∈ Finset.range (K+2), (ser K (K+1)).coeff i*(1/cv y)^i‖ ≤ (2*y)^K*B := by
    gcongr; linarith
  rw [mul_pow] at u
  nlinarith

/-- The primitive of the expansion. -/
def main (K : ℕ) (w : ℂ) : ℂ :=
  ∑ i ∈ Finset.range (K+1), (ser K (K+1)).coeff i*(w^(K+1-i)/((K+1-i:ℕ):ℂ)) +
    (ser K (K+1)).coeff (K+1)*Complex.log w

theorem main_deriv (K : ℕ) {w : ℂ} (hw : w ∈ Complex.slitPlane) : HasDerivAt (main K)
    (w^K*∑ i ∈ Finset.range (K+2), (ser K (K+1)).coeff i*(1/w)^i) w := by
  have wn : w ≠ 0 := Complex.slitPlane_ne_zero hw
  have a : HasDerivAt (fun w : ℂ => ∑ i ∈ Finset.range (K+1),
      (ser K (K+1)).coeff i*(w^(K+1-i)/((K+1-i:ℕ):ℂ)))
      (∑ i ∈ Finset.range (K+1), (ser K (K+1)).coeff i*w^(K-i)) w := by
    refine HasDerivAt.sum fun i hi => ?_
    have hi := Finset.mem_range.mp hi
    have n0 : ((K+1-i:ℕ):ℂ) ≠ 0 := by exact_mod_cast (show K+1-i ≠ 0 by omega)
    have := ((hasDerivAt_pow (K+1-i) w).div_const ((K+1-i:ℕ):ℂ)).const_mul ((ser K (K+1)).coeff i)
    convert this using 1
    rw [mul_div_cancel_left₀ _ n0]; congr 2; omega
  have b := (Complex.hasDerivAt_log hw).const_mul ((ser K (K+1)).coeff (K+1))
  convert a.add b using 1
  rw [Finset.sum_range_succ,mul_add,Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.mp hi
    have : w^K = w^(K-i)*w^i := by rw [← pow_add]; congr 1; omega
    rw [this,one_div,inv_pow]; field_simp; ring
  · rw [one_div,inv_pow,pow_succ]; field_simp; ring

theorem main_curve {K : ℕ} (hK : Odd K) : Tendsto (fun y : ℝ => (main K (cv y)).im) atTop
    (𝓝 (((ser K (K+1)).coeff (K+1)).re*(π/2))) := by
  have E := ser_ER K (K+1)
  -- the powers
  have pw (e : ℕ) (he : Even e) (e1 : e ≤ K+1) :
      Tendsto (fun y : ℝ => ((cv y)^e).im) atTop (𝓝 0) := by
    obtain ⟨C,C0,hC⟩ := curve_close (K+1)
    have lim : Tendsto (fun y : ℝ => (e*2^K*C)/y) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    refine squeeze_zero_norm' ?_ lim
    filter_upwards [eventually_ge_atTop 2] with y hy
    have y0 : 0 < y := by linarith
    obtain ⟨n1,n2⟩ := curve_norm y0
    obtain ⟨h1,-⟩ := cv_spec y0
    have re0 : (((y:ℂ)*Complex.I)^e).im = 0 := by
      obtain ⟨l,rfl⟩ := he
      rw [← two_mul,pow_mul,mul_pow,Complex.I_sq,
        show ((y:ℂ)^2*-1)^l = (((y^2*-1)^l:ℝ):ℂ) by push_cast; ring,Complex.ofReal_im]
    have d := pow_diff (a:=cv y) (b:=(y:ℂ)*Complex.I) (R:=2*y) (by linarith)
      (by simp [abs_of_pos y0]; linarith) e
    have dd : cv y - y*Complex.I = ((cv y).re:ℂ) := by
      apply Complex.ext <;> simp [h1]
    rw [dd,Complex.norm_real,Real.norm_eq_abs] at d
    have i := (Complex.abs_im_le_norm _).trans d
    rw [Complex.sub_im,re0,sub_zero] at i
    rw [Real.norm_eq_abs]
    refine i.trans ?_
    have g : (2*y)^(e-1) ≤ (2*y)^K := pow_le_pow_right₀ (by linarith) (by omega)
    calc _ ≤ (e:ℝ)*(2*y)^K*(C/y^(K+1)) := by gcongr; exact hC y hy
      _ = _ := by rw [mul_pow,pow_succ]; field_simp; ring
  have ar : Tendsto (fun y : ℝ => (cv y).arg) atTop (𝓝 (π/2)) := by
    obtain ⟨C,C0,hC⟩ := curve_close 0
    have q : Tendsto (fun y : ℝ => ((y⁻¹:ℝ):ℂ)*cv y) atTop (𝓝 Complex.I) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have lim : Tendsto (fun y : ℝ => C/y) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ lim
      filter_upwards [eventually_ge_atTop 2] with y hy
      have y0 : 0 < y := by linarith
      obtain ⟨h1,-⟩ := cv_spec y0
      have : ((y⁻¹:ℝ):ℂ)*cv y - Complex.I = (((cv y).re/y:ℝ):ℂ) := by
        apply Complex.ext
        · simp; ring
        · simp [h1]; rw [inv_mul_cancel₀ y0.ne']; ring
      rw [this,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos y0]
      have := hC y hy
      rw [pow_zero,div_one] at this
      gcongr
    have := (Complex.continuousAt_arg (x:=Complex.I) (Or.inr (by simp))).tendsto.comp q
    rw [Complex.arg_I] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y y0
    simp only [Function.comp]
    exact Complex.arg_real_mul _ (inv_pos.mpr y0)
  unfold main
  have s : Tendsto (fun y : ℝ => ∑ i ∈ Finset.range (K+1),
      ((ser K (K+1)).coeff i*((cv y)^(K+1-i)/((K+1-i:ℕ):ℂ))).im) atTop
      (𝓝 (∑ i ∈ Finset.range (K+1), 0)) := by
    refine tendsto_finset_sum _ fun i hi => ?_
    have hi := Finset.mem_range.mp hi
    rcases Nat.even_or_odd i with ev|od
    · have ee : Even (K+1-i) := by
        obtain ⟨a,ha⟩ := hK
        obtain ⟨b,hb⟩ := ev
        exact ⟨a+1-b,by omega⟩
      have := (pw _ ee (by omega)).const_mul (((ser K (K+1)).coeff i).re/((K+1-i:ℕ):ℝ))
      rw [mul_zero] at this
      refine this.congr fun y => ?_
      rw [Complex.mul_im,(E i).1,zero_mul,add_zero,
        show ((K+1-i:ℕ):ℂ) = (((K+1-i:ℕ):ℝ):ℂ) by push_cast; rfl,Complex.div_ofReal_im]
      ring
    · refine tendsto_const_nhds.congr fun y => ?_
      rw [(E i).2 od]; simp
  rw [Finset.sum_const_zero] at s
  have t := s.add (ar.const_mul ((ser K (K+1)).coeff (K+1)).re)
  rw [zero_add] at t
  refine t.congr fun y => ?_
  rw [Complex.add_im,Complex.im_sum,Complex.mul_im ((ser K (K+1)).coeff (K+1)),(E _).1,Complex.log_im]
  ring

theorem F_real (K : ℕ) {r : ℝ} (hr : -(1/2) < r) : (F K r).im = 0 := by
  unfold F
  have : (K:ℂ)*Psi r = ((K*(Psi r).re:ℝ):ℂ) := by
    apply Complex.ext
    · simp
    · simp [Psi_real hr]
  rw [this,← Complex.ofReal_exp,Complex.ofReal_im]

/-- **The sign of the residue coefficient.** -/
theorem coeff_sign (j : ℕ) :
    0 < (-1)^j*((ser (2*j+1) (2*j+2)).coeff (2*j+2)).re := by
  set K := 2*j+1
  have hK : Odd K := odd_two_mul_add_one j
  obtain ⟨P,hP,hPr⟩ := primitive (fun w hw => F_deriv K hw) fun r hr => F_real K hr
  have mono := rise_strict hP
  -- nonnegative values
  have nonneg (y : ℝ) (hy : 0 < y) : 0 ≤ rise P j y := by
    set B := Real.exp (K*(5+π+∫ x : ℝ, |x| ∂nu))
    have FB (w : ℂ) (h1 : -(1/2) < w.re) (h2 : ‖w‖ ≤ 2) : ‖F K w‖ ≤ B := by
      unfold F B
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have : ((K:ℂ)*Psi w).re = K*(Psi w).re := by simp
      rw [this]
      gcongr
      have ip : 0 ≤ (1/(w+1/2)).re := by
        rw [one_div,Complex.inv_re]
        have : 0 < (w+1/2).re := by simp; linarith
        have := Complex.normSq_nonneg (w+1/2)
        positivity
      have w1 : 1/2 < (w+1).re := by simp; linarith
      have Lb : ‖L (w+1)‖ ≤ 5+π+∫ x : ℝ, |x| ∂nu := by
        have i1 := moment_int 1
        simp only [pow_one] at i1
        have g : Integrable (fun x : ℝ => (5+π)+|x|) nu := (integrable_const _).add i1
        have := norm_integral_le_of_norm_le g (f:=fun x : ℝ => Complex.log (w+1+Complex.I*x))
          (Eventually.of_forall fun x => by
            have a := log_bound (z:=w+1+Complex.I*x) (a:=1/2) (by norm_num)
              (w1.le.trans (re_le_norm_shift _ x))
            have b := norm_shift_le (w+1) x
            have c := norm_add_le w 1
            rw [norm_one] at c
            norm_num at a
            linarith)
        rw [integral_add (integrable_const _) i1,integral_const] at this
        simpa using this
      unfold Psi
      rw [Complex.sub_re]
      linarith [Complex.re_le_norm (L (w+1))]
    have small (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) : -(B*t) ≤ rise P j t := by
      obtain ⟨h1,h2,h3,-⟩ := cv_spec ht
      have seg : ‖P (cv t) - P ((cv t).re:ℂ)‖ ≤ B*‖cv t - ((cv t).re:ℂ)‖ := by
        refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜:=ℂ) (f:=P) (f':=F K)
          (s:=segment ℝ ((cv t).re:ℂ) (cv t)) (fun w hw => (hP w ?_).hasDerivWithinAt)
          (fun w hw => FB w ?_ ?_) (convex_segment _ _) (left_mem_segment _ _ _)
          (right_mem_segment _ _ _)
        all_goals
          obtain ⟨a,b,ha,hb,hab,rfl⟩ := hw
        · have : (a•((cv t).re:ℂ)+b•cv t).re = (cv t).re := by simp; rw [← add_mul,hab,one_mul]
          rw [this]; exact h2
        · have : (a•((cv t).re:ℂ)+b•cv t).re = (cv t).re := by simp; rw [← add_mul,hab,one_mul]
          rw [this]; exact h2
        · have r : (a•((cv t).re:ℂ)+b•cv t).re = (cv t).re := by simp; rw [← add_mul,hab,one_mul]
          have i : (a•((cv t).re:ℂ)+b•cv t).im = b*t := by simp [h1]
          have := Complex.norm_le_abs_re_add_abs_im (a•((cv t).re:ℂ)+b•cv t)
          rw [r,i,abs_of_neg h3,abs_of_nonneg (by positivity)] at this
          have : b*t ≤ 1 := by nlinarith
          linarith
      have d : cv t - ((cv t).re:ℂ) = (t:ℂ)*Complex.I := by
        apply Complex.ext <;> simp [h1]
      rw [d,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] at seg
      have i := (Complex.abs_im_le_norm _).trans seg
      rw [Complex.sub_im,hPr _ h2,sub_zero] at i
      unfold rise
      have a1 : |(-1:ℝ)^j*(P (cv t)).im| ≤ B*t := by
        rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]; exact i
      have a2 := (abs_le.mp a1).1
      have a3 : 0 ≤ Real.exp ((2*j+1:ℕ)*(Psi (cv t)).re)*(-(cv t).re) :=
        mul_nonneg (Real.exp_pos _).le (by linarith)
      linarith
    have lim : Tendsto (fun t : ℝ => -(B*t)) (𝓝[>] 0) (𝓝 0) := by
      have c : Continuous fun t : ℝ => -(B*t) := by fun_prop
      have := c.tendsto 0
      simp only [mul_zero,neg_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto lim ?_
    filter_upwards [Ioo_mem_nhdsGT (show 0 < min 1 y from lt_min one_pos hy)] with t ht
    exact (small t ht.1 (ht.2.le.trans (min_le_left _ _))).trans
      (mono.monotoneOn ht.1 hy (ht.2.le.trans (min_le_right _ _)))
  -- the limit
  have lim : Tendsto (rise P j) atTop
      (𝓝 ((-1)^j*(((ser K (K+1)).coeff (K+1)).re*(π/2)) - 0)) := by
    have t1 : Tendsto (fun y : ℝ => (P (cv y)).im - (main K (cv y)).im) atTop (𝓝 0) := by
      obtain ⟨C,C0,hC⟩ := F_expand K
      have lim : Tendsto (fun y : ℝ => 27*C/y) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      refine squeeze_zero_norm' ?_ lim
      filter_upwards [eventually_ge_atTop 6] with y hy
      have y0 : 0 < y := by linarith
      obtain ⟨h1,h2,h3,-⟩ := cv_spec y0
      set V := {w : ℂ | -(1/2) < w.re} ∩ {w : ℂ | y-1 < w.re+w.im}
      have cV : Convex ℝ V := by
        refine (conv_right _).inter ?_
        have : IsLinearMap ℝ fun w : ℂ => w.re+w.im :=
          ⟨fun a b => by simp; ring,fun a b => by simp; ring⟩
        exact convex_halfSpace_gt this _
      have nV (w : ℂ) (hw : w ∈ V) : y/3 ≤ ‖w‖ := by
        have a : y-1 < w.re+w.im := hw.2
        have := Complex.re_le_norm w
        have := Complex.im_le_norm w
        linarith
      have sV (w : ℂ) (hw : w ∈ V) : w ∈ Complex.slitPlane := by
        have a : y-1 < w.re+w.im := hw.2
        rcases lt_or_le 0 w.re with r|r
        · exact Or.inl r
        · exact Or.inr (by intro i; rw [i] at a; linarith)
      have b := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜:=ℂ) (s:=V)
        (f:=fun w => P w - main K w) (C:=9*C/y^2)
        (fun w hw => ((hP w hw.1).sub (main_deriv K (sV w hw))).hasDerivWithinAt)
        (fun w hw => by
          have n := nV w hw
          refine (hC w (by linarith) (le_of_lt hw.1)).trans ?_
          have w0 : 0 < ‖w‖ := by linarith
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : y^2 ≤ 9*‖w‖^2 := by nlinarith
          nlinarith) cV (x:=(y:ℂ)) (y:=cv y)
        ⟨show -(1/2) < ((y:ℂ)).re by simp; linarith,show y-1 < (y:ℂ).re+(y:ℂ).im by simp⟩
        ⟨h2,show y-1 < (cv y).re+(cv y).im by rw [h1]; linarith⟩
      have n3 : ‖cv y - (y:ℂ)‖ ≤ 3*y := by
        have := norm_sub_le (cv y) (y:ℂ)
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos y0] at this
        linarith [(curve_norm y0).2]
      have real0 : (main K (y:ℂ)).im = 0 := by
        have E := ser_ER K (K+1)
        unfold main
        rw [Complex.add_im,Complex.im_sum,Complex.mul_im ((ser K (K+1)).coeff (K+1)),(E _).1,
          ← Complex.ofReal_log y0.le,Complex.ofReal_im,mul_zero,zero_mul,add_zero,add_zero]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [Complex.mul_im,(E i).1,zero_mul,add_zero,
          show (y:ℂ)^(K+1-i)/((K+1-i:ℕ):ℂ) = ((y^(K+1-i)/((K+1-i:ℕ):ℝ):ℝ):ℂ) by push_cast; rfl,
          Complex.ofReal_im,mul_zero]
      have i := (Complex.abs_im_le_norm _).trans b
      beta_reduce at i
      rw [Complex.sub_im,Complex.sub_im,Complex.sub_im,hPr y (by linarith),real0,sub_zero,sub_zero] at i
      rw [Real.norm_eq_abs]
      refine i.trans ?_
      calc _ ≤ 9*C/y^2*(3*y) := by gcongr
        _ = _ := by field_simp; ring
    have t2 : Tendsto (fun y : ℝ => (P (cv y)).im) atTop
        (𝓝 (((ser K (K+1)).coeff (K+1)).re*(π/2))) := by
      have := t1.add (main_curve hK)
      rw [zero_add] at this
      exact this.congr fun y => by ring
    have t3 : Tendsto (fun y : ℝ => Real.exp ((2*j+1:ℕ)*(Psi (cv y)).re)*(cv y).re) atTop (𝓝 0) := by
      obtain ⟨C1,c1,hC1⟩ := F_growth K
      obtain ⟨C2,c2,hC2⟩ := curve_close (K+1)
      have lim : Tendsto (fun y : ℝ => C1*C2/y) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
      refine squeeze_zero_norm' ?_ lim
      filter_upwards [eventually_ge_atTop 2] with y hy
      have y0 : 0 < y := by linarith
      have e : Real.exp ((2*j+1:ℕ)*(Psi (cv y)).re) = ‖F K (cv y)‖ := by
        unfold F
        rw [Complex.norm_exp]; congr 1; simp [K]
      rw [e,Real.norm_eq_abs,abs_mul,abs_of_nonneg (norm_nonneg _)]
      calc _ ≤ C1*y^K*(C2/y^(K+1)) := by gcongr; exacts [hC1 y hy,hC2 y hy]
        _ = _ := by rw [pow_succ]; field_simp; ring
    exact (t2.const_mul _).sub t3
  have fin : rise P j 1 ≤ (-1)^j*(((ser K (K+1)).coeff (K+1)).re*(π/2)) - 0 := by
    refine ge_of_tendsto lim ?_
    filter_upwards [eventually_ge_atTop 1] with y hy
    exact mono.monotoneOn (show (1:ℝ) ∈ Ioi 0 by norm_num) (show y ∈ Ioi 0 from by
      show 0 < y; linarith) hy
  have p1 : rise P j (1/2) < rise P j 1 :=
    mono (show (1/2:ℝ) ∈ Ioi 0 by norm_num) (show (1:ℝ) ∈ Ioi 0 by norm_num) (by norm_num)
  have p0 := nonneg (1/2) (by norm_num)
  have pi := Real.pi_pos
  have q : 0 < ((-1)^j*((ser K (K+1)).coeff (K+1)).re)*(π/2) := by linarith
  exact (mul_pos_iff_of_pos_right (by positivity)).mp q

end SignLaws.Shape
