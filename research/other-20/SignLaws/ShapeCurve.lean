import SignLaws.ShapePsi
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# The curve on which the imaginary part is `π/2`

For every height `y > 0` there is exactly one point `cv y` with this imaginary part, and it lies
to the left of the imaginary axis. Along this curve a suitable function increases.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Real Interval
namespace SignLaws.Shape

theorem D_im_neg {w : ℂ} (hw : -(1/2) ≤ w.re) (hy : 0 < w.im) : (D w).im < 0 := by
  have := D_im_le hw hy 1
  have k : 0 < w.re+1/2+(1:ℕ) := by push_cast; linarith
  have : 0 < 2*w.im*(w.re+1/2+(1:ℕ))/((w.re+1/2+(1:ℕ))^2+w.im^2)^2 := by positivity
  linarith

theorem half_ne' {w : ℂ} (hy : 0 < w.im) : w+1/2 ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this; linarith

theorem im_path {y : ℝ} (hy : 0 < y) {x : ℝ} (hx : -1 < x) :
    HasDerivAt (fun x : ℝ => (Psi (x+y*Complex.I)).im) (D (x+y*Complex.I)).im x := by
  have h := (Psi_deriv (w:=x+y*Complex.I) (by simpa using hx) (half_ne' (by simpa using hy)))
  have p : HasDerivAt (fun x : ℝ => (x:ℂ)+y*Complex.I) 1 x :=
    (Complex.ofRealCLM.hasDerivAt (x:=x)).add_const _
  have := h.comp x p
  rw [mul_one] at this
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt x this

theorem im_anti {y : ℝ} (hy : 0 < y) :
    StrictAntiOn (fun x : ℝ => (Psi (x+y*Complex.I)).im) (Ici (-(1/2))) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _)
    (fun x hx => (im_path hy (by have : -(1/2) ≤ x := hx; linarith)).continuousAt.continuousWithinAt)
    fun x hx => ?_
  rw [interior_Ici] at hx
  have hx : -(1/2) < x := hx
  rw [(im_path hy (by linarith)).deriv]
  exact D_im_neg (by simpa using hx.le) (by simpa using hy)

theorem point_form (w : ℂ) : ((w.re:ℂ)+w.im*Complex.I) = w := Complex.re_add_im w

theorem curve_exists {y : ℝ} (hy : 0 < y) :
    ∃ w : ℂ, w.im = y ∧ -(1/2) < w.re ∧ w.re < 0 ∧ (Psi w).im = π/2 := by
  have c : ContinuousOn (fun x : ℝ => (Psi (x+y*Complex.I)).im) (Icc (-(1/2)) 0) :=
    fun x hx => (im_path hy (by have := hx.1; linarith)).continuousAt.continuousWithinAt
  have l := im_left hy
  have r := im_axis hy
  obtain ⟨x,hx,h⟩ := intermediate_value_Ioo' (by norm_num) c (show π/2 ∈ Ioo _ _ from
    ⟨by simpa using r,by simpa using l⟩)
  exact ⟨x+y*Complex.I,by simp,by simpa using hx.1,by simpa using hx.2,h⟩

/-- The point of the curve at the height `y`. -/
def cv (y : ℝ) : ℂ := if h : 0 < y then (curve_exists h).choose else 0

theorem cv_spec {y : ℝ} (hy : 0 < y) :
    (cv y).im = y ∧ -(1/2) < (cv y).re ∧ (cv y).re < 0 ∧ (Psi (cv y)).im = π/2 := by
  unfold cv; rw [dif_pos hy]; exact (curve_exists hy).choose_spec

theorem cv_unique {w : ℂ} (hy : 0 < w.im) (hr : -(1/2) ≤ w.re) (h : (Psi w).im = π/2) :
    w = cv w.im := by
  obtain ⟨a,b,-,d⟩ := cv_spec hy
  have := (im_anti hy).injOn (show w.re ∈ Ici (-(1/2)) from hr)
    (show (cv w.im).re ∈ Ici (-(1/2)) from b.le) (by
    beta_reduce
    rw [point_form]
    have : (((cv w.im).re:ℂ)+w.im*Complex.I) = cv w.im := by
      conv_lhs => rw [← a]
      rw [a]
      conv_rhs => rw [← point_form (cv w.im),a]
    rw [this,h,d])
  exact Complex.ext this a.symm

theorem Psi_strict {w : ℂ} (hw : -(1/2) < w.re) : HasStrictDerivAt Psi (D w) w := by
  have d : DifferentiableOn ℂ Psi {w : ℂ | -(1/2) < w.re} := fun z hz =>
    (Psi_deriv (by have : -(1/2) < z.re := hz; linarith) (half_ne hz)).differentiableAt.differentiableWithinAt
  have a : AnalyticAt ℂ Psi w := d.analyticAt ((open_right _).mem_nhds hw)
  have := (a.contDiffAt (n:=1)).hasStrictDerivAt le_rfl
  rwa [(Psi_deriv (by linarith) (half_ne hw)).deriv] at this

/-- The curve is differentiable. -/
theorem cv_deriv {y : ℝ} (hy : 0 < y) : ∃ d : ℂ, HasDerivAt cv d y ∧ d.im = 1 ∧
    (D (cv y)*d).im = 0 ∧ 0 < (D (cv y)*d).re := by
  obtain ⟨h1,h2,h3,h4⟩ := cv_spec hy
  set w := cv y
  have st := Psi_strict h2
  have dneg := D_im_neg h2.le (by rw [h1]; exact hy)
  have d0 : D w ≠ 0 := by intro h; rw [h] at dneg; simp at dneg
  set φ := st.localInverse Psi (D w) w d0
  have sφ : HasStrictDerivAt φ (D w)⁻¹ (Psi w) := st.to_localInverse d0
  have rφ : ∀ᶠ z in 𝓝 (Psi w), Psi (φ z) = z :=
    (st.hasStrictFDerivAt_equiv d0).eventually_right_inverse
  have φ0 : φ (Psi w) = w := (st.hasStrictFDerivAt_equiv d0).localInverse_apply_image
  set v := (Psi w).re
  have e0 : ((v:ℂ)+(π/2:ℝ)*Complex.I) = Psi w := by rw [← h4]; exact point_form _
  have sl : HasStrictDerivAt (fun t : ℝ => (t:ℂ)+(π/2:ℝ)*Complex.I) 1 v :=
    (Complex.ofRealCLM.hasStrictDerivAt (x:=v)).add_const _
  set γ := fun t : ℝ => φ ((t:ℂ)+(π/2:ℝ)*Complex.I)
  have γ0 : γ v = w := by unfold γ; beta_reduce; rw [e0,φ0]
  have sγ : HasStrictDerivAt γ (D w)⁻¹ v := by
    have := HasStrictDerivAt.comp (h₂:=φ) v (by rw [e0]; exact sφ) sl
    rwa [mul_one] at this
  have sg : HasStrictDerivAt (fun t => (γ t).im) ((D w)⁻¹).im v :=
    Complex.imCLM.hasStrictFDerivAt.comp_hasStrictDerivAt v sγ
  have ip : 0 < ((D w)⁻¹).im := by
    rw [Complex.inv_im]
    exact div_pos (by linarith) (Complex.normSq_pos.mpr d0)
  set ρ := sg.localInverse _ _ _ ip.ne'
  have sρ : HasStrictDerivAt ρ (((D w)⁻¹).im)⁻¹ ((γ v).im) := sg.to_localInverse ip.ne'
  have rρ : ∀ᶠ t in 𝓝 ((γ v).im), (γ (ρ t)).im = t :=
    (sg.hasStrictFDerivAt_equiv ip.ne').eventually_right_inverse
  have ρ0 : ρ ((γ v).im) = v := (sg.hasStrictFDerivAt_equiv ip.ne').localInverse_apply_image
  have y0 : (γ v).im = y := by rw [γ0,h1]
  rw [y0] at sρ rρ ρ0
  have c1 : HasDerivAt (fun t => γ (ρ t)) ((((D w)⁻¹).im)⁻¹ • (D w)⁻¹) y :=
    HasDerivAt.scomp (g₁:=γ) (h:=ρ) y (by rw [ρ0]; exact sγ.hasDerivAt) sρ.hasDerivAt
  have ev : cv =ᶠ[𝓝 y] fun t => γ (ρ t) := by
    have tρ : Tendsto ρ (𝓝 y) (𝓝 v) := by
      have := sρ.hasDerivAt.continuousAt.tendsto; rwa [ρ0] at this
    have tl : Tendsto (fun t : ℝ => (t:ℂ)+(π/2:ℝ)*Complex.I) (𝓝 v) (𝓝 (Psi w)) := by
      have := sl.hasDerivAt.continuousAt.tendsto; rwa [e0] at this
    have tγ : Tendsto γ (𝓝 v) (𝓝 w) := by
      have := sγ.hasDerivAt.continuousAt.tendsto; rwa [γ0] at this
    filter_upwards [rρ,(tl.comp tρ).eventually rφ,
      (tγ.comp tρ).eventually ((open_right (-(1/2))).mem_nhds h2),eventually_gt_nhds hy]
      with t a b c d
    have q := cv_unique (w:=γ (ρ t)) (by rw [a]; exact d) (le_of_lt c) (by
      have b : Psi (γ (ρ t)) = ((ρ t:ℂ)+(π/2:ℝ)*Complex.I) := b
      rw [b]; simp)
    rw [a] at q
    exact q.symm
  refine ⟨_,c1.congr_of_eventuallyEq ev,?_,?_,?_⟩
  · rw [Complex.smul_im,smul_eq_mul,inv_mul_cancel₀ ip.ne']
  · rw [mul_smul_comm,mul_inv_cancel₀ d0,Complex.smul_im,Complex.one_im,smul_zero]
  · rw [mul_smul_comm,mul_inv_cancel₀ d0,Complex.smul_re]
    simp only [Complex.one_re,smul_eq_mul,mul_one]
    exact inv_pos.mpr ip

/-- The power of the reciprocal Cauchy transform. -/
def F (K : ℕ) (w : ℂ) : ℂ := Complex.exp (K*Psi w)

theorem F_curve {j : ℕ} {y : ℝ} (hy : 0 < y) : F (2*j+1) (cv y) =
    ((-1)^j*Real.exp ((2*j+1:ℕ)*(Psi (cv y)).re) : ℝ)*Complex.I := by
  unfold F
  have := (cv_spec hy).2.2.2
  conv_lhs => rw [← point_form (Psi (cv y)),this]
  rw [mul_add,Complex.exp_add]
  have e : Complex.exp (((2*j+1:ℕ):ℂ)*(((π/2:ℝ):ℂ)*Complex.I)) = (-1)^j*Complex.I := by
    rw [show ((2*j+1:ℕ):ℂ)*(((π/2:ℝ):ℂ)*Complex.I) = j*(π*Complex.I) + π/2*Complex.I by
      push_cast; ring,Complex.exp_add,Complex.exp_nat_mul,Complex.exp_pi_mul_I,Complex.exp_pi_div_two_mul_I]
  rw [e]; push_cast; ring

/-- The function that increases along the curve. -/
def rise (P : ℂ → ℂ) (j : ℕ) (y : ℝ) : ℝ :=
  (-1)^j*(P (cv y)).im - Real.exp ((2*j+1:ℕ)*(Psi (cv y)).re)*(cv y).re

theorem rise_strict {P : ℂ → ℂ} {j : ℕ}
    (hP : ∀ w : ℂ, -(1/2) < w.re → HasDerivAt P (F (2*j+1) w) w) :
    StrictMonoOn (rise P j) (Ioi 0) := by
  have dd (y : ℝ) (hy : 0 < y) : ∃ r : ℝ, 0 < r ∧ HasDerivAt (rise P j) r y := by
    obtain ⟨d,h1,h2,h3,h4⟩ := cv_deriv hy
    obtain ⟨a1,a2,a3,a4⟩ := cv_spec hy
    have p1 : HasDerivAt (fun y => P (cv y)) (F (2*j+1) (cv y)*d) y := (hP _ a2).comp y h1
    have p2 : HasDerivAt (fun y => Psi (cv y)) (D (cv y)*d) y :=
      (Psi_strict a2).hasDerivAt.comp y h1
    have q1 : HasDerivAt (fun y => (P (cv y)).im) (F (2*j+1) (cv y)*d).im y :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt y p1
    have q2 : HasDerivAt (fun y => (Psi (cv y)).re) (D (cv y)*d).re y :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt y p2
    have q3 : HasDerivAt (fun y => (cv y).re) d.re y :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt y h1
    have q4 := (q1.const_mul ((-1:ℝ)^j)).sub (((q2.const_mul ((2*j+1:ℕ):ℝ)).exp).mul q3)
    refine ⟨_,?_,q4⟩
    rw [F_curve hy]
    set e := Real.exp ((2*j+1:ℕ)*(Psi (cv y)).re)
    have e0 : 0 < e := Real.exp_pos _
    have s : ((((-1)^j*e:ℝ):ℂ)*Complex.I*d).im = (-1)^j*e*d.re := by
      rw [mul_assoc,Complex.im_ofReal_mul]; simp
    rw [s]
    have sq : ((-1:ℝ)^j)*((-1)^j*e*d.re) = e*d.re := by
      rw [← mul_assoc,← mul_assoc,← pow_add,← two_mul,pow_mul]; simp
    rw [sq]
    have : 0 < e*(((2*j+1:ℕ):ℝ)*(D (cv y)*d).re)*(-(cv y).re) := by
      have : 0 < -(cv y).re := by linarith
      positivity
    linarith
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (fun y hy => ?_) fun y hy => ?_
  · obtain ⟨r,-,h⟩ := dd y hy; exact h.continuousAt.continuousWithinAt
  · rw [interior_Ioi] at hy
    obtain ⟨r,h0,h⟩ := dd y hy; rw [h.deriv]; exact h0

theorem F_deriv (K : ℕ) {w : ℂ} (hw : -(1/2) < w.re) : DifferentiableAt ℂ (F K) w :=
  ((Psi_strict hw).hasDerivAt.differentiableAt.const_mul _).cexp

theorem scale_half {t x : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hx : -(1/2) < x) : -(1/2) < t*x := by
  rcases le_total 0 x with h|h
  · have := mul_nonneg ht.1 h; linarith
  · have := mul_le_mul_of_nonpos_right ht.2 h; linarith

/-- The primitive that is real on the real axis. -/
theorem primitive {f : ℂ → ℂ} (hf : ∀ w : ℂ, -(1/2) < w.re → DifferentiableAt ℂ f w)
    (hr : ∀ r : ℝ, -(1/2) < r → (f r).im = 0) : ∃ P : ℂ → ℂ,
    (∀ w : ℂ, -(1/2) < w.re → HasDerivAt P (f w) w) ∧ ∀ r : ℝ, -(1/2) < r → (P r).im = 0 := by
  set U := {w : ℂ | -(1/2) < w.re}
  have Uo : IsOpen U := open_right _
  have dU : DifferentiableOn ℂ f U := fun w hw => (hf w hw).differentiableWithinAt
  have cf : ContinuousOn f U := dU.continuousOn
  have cd : ContinuousOn (deriv f) U := (dU.deriv Uo).continuousOn
  have star (w : ℂ) (hw : w ∈ U) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : (t:ℂ)*w ∈ U := by
    show -(1/2) < ((t:ℂ)*w).re
    have hw : -(1/2) < w.re := hw
    rw [Complex.re_ofReal_mul]
    exact scale_half ht hw
  refine ⟨fun w => ∫ t in (0:ℝ)..1, f (t*w)*w,fun w hw => ?_,fun r hr' => ?_⟩
  · obtain ⟨ε,ε0,hε⟩ := Metric.isOpen_iff.mp Uo w hw
    set B := Metric.closedBall w (ε/2)
    have BU : B ⊆ U := (Metric.closedBall_subset_ball (by linarith)).trans hε
    set g' := fun (z : ℂ) (t : ℝ) => deriv f (t*z)*t*z + f (t*z)
    have maps : MapsTo (fun p : ℂ × ℝ => (p.2:ℂ)*p.1) (B ×ˢ Icc (0:ℝ) 1) U :=
      fun p hp => star _ (BU hp.1) _ hp.2
    have mc : ContinuousOn (fun p : ℂ × ℝ => (p.2:ℂ)*p.1) (B ×ˢ Icc (0:ℝ) 1) := by fun_prop
    have cg : ContinuousOn (fun p : ℂ × ℝ => g' p.1 p.2) (B ×ˢ Icc (0:ℝ) 1) :=
      (((cd.comp mc maps).mul (by fun_prop)).mul (by fun_prop)).add (cf.comp mc maps)
    obtain ⟨C,hC⟩ := ((isCompact_closedBall w (ε/2)).prod isCompact_Icc).exists_bound_of_continuousOn cg
    have hB (z : ℂ) (hz : z ∈ B) : ContinuousOn (fun t : ℝ => f (t*z)*z) (Icc 0 1) :=
      (cf.comp (by fun_prop) fun t ht => star z (BU hz) t ht).mul continuousOn_const
    have wB : w ∈ B := Metric.mem_closedBall_self (by linarith)
    have hg' : ContinuousOn (g' w) (Icc 0 1) :=
      cg.comp (f:=fun t : ℝ => ((w,t) : ℂ × ℝ)) (by fun_prop) fun t ht => ⟨wB,ht⟩
    have sub : Ι (0:ℝ) 1 ⊆ Icc 0 1 := by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
    have key := (_root_.intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ:=volume) (F:=fun z (t:ℝ) => f (t*z)*z) (F':=g') (x₀:=w) (a:=0) (b:=1)
      (bound:=fun _ => C) (half_pos ε0) ?_ ?_ ?_ ?_ ?_ ?_).2
    · convert key using 1
      have ft : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt (fun t : ℝ => (t:ℂ)*f (t*w)) (g' w t) t := by
        intro t ht
        rw [uIcc_of_le zero_le_one] at ht
        have a : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
        have b : HasDerivAt (fun t : ℝ => (t:ℂ)*w) (1*w) t := a.mul_const w
        have c := (hf _ (star w hw t ht)).hasDerivAt.comp t b
        convert a.mul c using 1
        unfold g'; simp only [Function.comp]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt ft]
      · simp
      · exact (by rwa [uIcc_of_le zero_le_one] : ContinuousOn (g' w) (uIcc 0 1)).intervalIntegrable
    · filter_upwards [Metric.closedBall_mem_nhds w (half_pos ε0)] with z hz
      exact ((hB z hz).mono sub).aestronglyMeasurable measurableSet_uIoc
    · exact (by rw [uIcc_of_le zero_le_one]; exact hB w wB :
        ContinuousOn (fun t : ℝ => f (t*w)*w) (uIcc 0 1)).intervalIntegrable
    · exact (hg'.mono sub).aestronglyMeasurable measurableSet_uIoc
    · exact Eventually.of_forall fun t ht z hz =>
        hC (z,t) ⟨Metric.ball_subset_closedBall hz,sub ht⟩
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun t ht z hz => ?_
      have zB := Metric.ball_subset_closedBall hz
      have b : HasDerivAt (fun z : ℂ => (t:ℂ)*z) t z := by
        simpa using (hasDerivAt_id z).const_mul (t:ℂ)
      have c := (hf _ (star z (BU zB) t (sub ht))).hasDerivAt.comp z b
      convert c.mul (hasDerivAt_id z) using 1
      unfold g'; simp
  · beta_reduce
    have e : ∫ t in (0:ℝ)..1, f (t*(r:ℂ))*r = ∫ t in (0:ℝ)..1, (((f (t*(r:ℂ))).re*r:ℝ):ℂ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le zero_le_one] at ht
      have := hr (t*r) (scale_half ht hr')
      beta_reduce
      push_cast at this ⊢
      congr 1
      exact Complex.ext (by simp) (by simpa using this)
    rw [e,intervalIntegral.integral_ofReal,Complex.ofReal_im]

end SignLaws.Shape
