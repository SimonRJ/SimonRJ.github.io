import Mathlib.Analysis.Distribution.FourierSchwartz
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.CharacteristicFunction

/-!
# From characteristic functions to open sets

If the characteristic functions of uniform distributions on finite sets converge to the
characteristic function of a probability measure, then the share of an open set is
asymptotically at least its measure.
-/
noncomputable section
open Finset Filter Topology MeasureTheory
open scoped Real FourierTransform RealInnerProductSpace SchwartzMap ContDiff
namespace SignLaws.Fix

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {β : Type*}

/-- The mean over a finite set. -/
def av (s : Finset β) (f : β → ℂ) : ℂ := (∑ B ∈ s, f B)/(s.card:ℂ)

theorem av_norm (s : Finset β) (f : β → ℂ) (h : ∀ B ∈ s, ‖f B‖ ≤ 1) : ‖av s f‖ ≤ 1 := by
  unfold av
  rw [norm_div,Complex.norm_natCast]
  refine div_le_one_of_le₀ ((norm_sum_le_of_le _ h).trans ?_) (Nat.cast_nonneg _)
  simp

theorem av_schwartz {s : ℕ → Finset β} {X : ℕ → β → V} {μ : Measure V} [IsProbabilityMeasure μ]
    (h : ∀ t : V, Tendsto (fun n => av (s n) fun B => Complex.exp ((⟪X n B,t⟫:ℝ)*Complex.I)) atTop
      (𝓝 (charFun μ t))) (f : 𝓢(V,ℂ)) :
    Tendsto (fun n => av (s n) fun B => f (X n B)) atTop (𝓝 (∫ x, f x ∂μ)) := by
  set F : 𝓢(V,ℂ) := SchwartzMap.fourierTransformCLM ℂ f
  have inv (x : V) : f x = ∫ ξ : V, Complex.exp ((⟪x,(2*π)•ξ⟫:ℝ)*Complex.I)*F ξ := by
    have := congrFun (Continuous.fourier_inversion f.continuous f.integrable F.integrable) x
    rw [← this,Real.fourierIntegralInv_eq']
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    beta_reduce
    rw [smul_eq_mul,real_inner_smul_right,real_inner_comm]
    rfl
  have ec (x : V) : Continuous fun ξ : V => Complex.exp ((⟪x,(2*π)•ξ⟫:ℝ)*Complex.I) := by fun_prop
  have en (x ξ : V) : ‖Complex.exp ((⟪x,(2*π)•ξ⟫:ℝ)*Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have ei (x : V) : Integrable fun ξ : V => Complex.exp ((⟪x,(2*π)•ξ⟫:ℝ)*Complex.I)*F ξ :=
    F.integrable.bdd_mul (ec x).aestronglyMeasurable ⟨1,fun ξ => (en x ξ).le⟩
  have a (n : ℕ) : av (s n) (fun B => f (X n B)) =
      ∫ ξ : V, av (s n) (fun B => Complex.exp ((⟪X n B,(2*π)•ξ⟫:ℝ)*Complex.I))*F ξ := by
    unfold av
    simp_rw [inv]
    rw [← integral_finset_sum _ fun B _ => ei _,← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    beta_reduce
    rw [← sum_mul]; ring
  have b : ∫ x, f x ∂μ = ∫ ξ : V, charFun μ ((2*π)•ξ)*F ξ := by
    simp_rw [inv]
    rw [integral_integral_swap]
    · refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      beta_reduce
      rw [integral_mul_const]; rfl
    · have g : Integrable (fun z : V×V => F z.2) (μ.prod volume) := by
        simpa using (integrable_const (μ:=μ) (1:ℂ)).mul_prod F.integrable
      refine g.bdd_mul ?_ ⟨1,?_⟩
      · exact (by fun_prop : Continuous fun z : V×V => Complex.exp ((⟪z.1,(2*π)•z.2⟫:ℝ)*Complex.I)).aestronglyMeasurable
      · exact fun z => (en _ _).le
  rw [b]
  simp_rw [a]
  refine tendsto_integral_filter_of_dominated_convergence (fun ξ => ‖F ξ‖) (Eventually.of_forall fun n => ?_)
    (Eventually.of_forall fun n => Eventually.of_forall fun ξ => ?_) F.integrable.norm
    (Eventually.of_forall fun ξ => (h _).mul_const _)
  · refine Continuous.aestronglyMeasurable ?_
    unfold av
    exact ((continuous_finset_sum _ fun B _ => ec _).div_const _).mul F.continuous
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (av_norm _ _ fun B _ => (en _ _).le)

/-- A smooth function with compact support is a Schwartz function. -/
def cs (g : V → ℝ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) : 𝓢(V,ℂ) where
  toFun x := (g x : ℂ)
  smooth' := Complex.ofRealCLM.contDiff.comp hg
  decay' k n := by
    have h1 : ContDiff ℝ ∞ fun x => (g x : ℂ) := Complex.ofRealCLM.contDiff.comp hg
    have c1 : HasCompactSupport fun x => (g x : ℂ) := hc.comp_left (g:=fun y : ℝ => (y:ℂ)) (by simp)
    have c2 : HasCompactSupport (iteratedFDeriv ℝ n fun x => (g x : ℂ)) := c1.iteratedFDeriv n
    have k1 : Continuous fun x => ‖x‖^k*‖iteratedFDeriv ℝ n (fun x => (g x : ℂ)) x‖ :=
      (continuous_norm.pow k).mul (h1.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
    have k2 : HasCompactSupport fun x => ‖x‖^k*‖iteratedFDeriv ℝ n (fun x => (g x : ℂ)) x‖ :=
      c2.norm.mul_left
    obtain ⟨C,hC⟩ := k2.exists_bound_of_continuous k1
    exact ⟨C,fun x => (le_abs_self _).trans (hC x)⟩

/-- Smooth functions with compact support below the indicator of an open set. -/
theorem bumps {U : Set V} (hU : IsOpen U) : ∃ g : ℕ → V → ℝ, (∀ j, ContDiff ℝ ∞ (g j)) ∧
    (∀ j, HasCompactSupport (g j)) ∧ (∀ j x, 0 ≤ g j x ∧ g j x ≤ U.indicator 1 x) ∧
    ∀ x, Tendsto (fun j => g j x) atTop (𝓝 (U.indicator 1 x)) := by
  obtain ⟨f,f1,f2,f3⟩ := hU.exists_smooth_support_eq
  have f3 (x : V) : f x ∈ Set.Icc (0:ℝ) 1 := f3 ⟨x,rfl⟩
  let b (j : ℕ) : ContDiffBump (0:V) := ⟨(j:ℝ)+1,(j:ℝ)+2,by positivity,by linarith⟩
  have q (j : ℕ) (x : V) : f x*b j x ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (f3 x).1 (b j).nonneg,mul_le_one₀ (f3 x).2 (b j).nonneg (b j).le_one⟩
  have z (x : V) (h : x ∉ U) : f x = 0 := by
    rw [← f1] at h; exact Function.nmem_support.mp h
  refine ⟨fun j x => 1-(1-f x*b j x)^(j+1),fun j => ?_,fun j => ?_,fun j x => ⟨?_,?_⟩,fun x => ?_⟩
  · exact contDiff_const.sub ((contDiff_const.sub (f2.mul (b j).contDiff)).pow _)
  · refine ((b j).hasCompactSupport.mul_left (f:=f)).comp_left (g:=fun y : ℝ => 1-(1-y)^(j+1)) (by simp)
  · beta_reduce
    have := pow_le_one₀ (n:=j+1) (sub_nonneg.mpr (q j x).2) (by linarith [(q j x).1])
    linarith
  · by_cases h : x ∈ U
    · rw [Set.indicator_of_mem h]
      have := pow_nonneg (sub_nonneg.mpr (q j x).2) (j+1)
      simp only [Pi.one_apply]; linarith
    · rw [Set.indicator_of_not_mem h]; beta_reduce; rw [z x h]; simp
  · by_cases h : x ∈ U
    · rw [Set.indicator_of_mem h]
      have p : 0 < f x := by
        have : x ∈ Function.support f := by rwa [f1]
        exact (f3 x).1.lt_of_ne' this
      have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (r:=1-f x) (by linarith [(f3 x).2]) (by linarith)).comp
        (tendsto_add_atTop_nat 1)
      have t := t.const_sub 1
      rw [sub_zero] at t
      refine t.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with j hj
      have : b j x = 1 := (b j).one_of_mem_closedBall (by
        rw [mem_closedBall_zero_iff]
        have := (Nat.le_ceil ‖x‖).trans (Nat.cast_le.mpr hj)
        change ‖x‖ ≤ (j:ℝ)+1
        linarith)
      simp only [Function.comp]
      rw [this,mul_one]
    · rw [Set.indicator_of_not_mem h]
      refine tendsto_const_nhds.congr fun j => ?_
      beta_reduce; rw [z x h]; simp

/-- **Open sets.** -/
theorem open_share {s : ℕ → Finset β} {X : ℕ → β → V} {μ : Measure V} [IsProbabilityMeasure μ]
    (h : ∀ t : V, Tendsto (fun n => av (s n) fun B => Complex.exp ((⟪X n B,t⟫:ℝ)*Complex.I)) atTop
      (𝓝 (charFun μ t))) {U : Set V} (hU : IsOpen U) [DecidablePred fun x => x ∈ U] {c : ℝ} (hc : c < (μ U).toReal) :
    ∀ᶠ n in atTop, c < (((s n).filter fun B => X n B ∈ U).card:ℝ)/(s n).card := by
  obtain ⟨g,g1,g2,g3,g4⟩ := bumps hU
  have lim : Tendsto (fun j => ∫ x, g j x ∂μ) atTop (𝓝 (μ U).toReal) := by
    have : (μ U).toReal = ∫ x, U.indicator (1 : V → ℝ) x ∂μ := by
      rw [integral_indicator_one hU.measurableSet]; rfl
    rw [this]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      (fun j => (g1 j).continuous.aestronglyMeasurable) (integrable_const _)
      (fun j => Eventually.of_forall fun x => ?_) (Eventually.of_forall g4)
    rw [Real.norm_eq_abs,abs_of_nonneg (g3 j x).1]
    exact (g3 j x).2.trans (Set.indicator_le_self' (fun _ _ => zero_le_one) x)
  obtain ⟨j,hj⟩ := (lim.eventually_const_lt hc).exists
  have t := av_schwartz h (cs (g j) (g1 j) (g2 j))
  have e1 : ∫ x, cs (g j) (g1 j) (g2 j) x ∂μ = ((∫ x, g j x ∂μ : ℝ):ℂ) := integral_ofReal
  have e2 (n : ℕ) : av (s n) (fun B => cs (g j) (g1 j) (g2 j) (X n B)) =
      (((∑ B ∈ s n, g j (X n B))/(s n).card : ℝ):ℂ) := by
    unfold av; push_cast; rfl
  rw [e1] at t
  simp_rw [e2] at t
  have t := (Complex.continuous_re.tendsto _).comp t
  simp only [Function.comp_def,Complex.ofReal_re] at t
  filter_upwards [t.eventually_const_lt hj] with n hn
  refine hn.trans_le ?_
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [card_filter,Nat.cast_sum]
  refine sum_le_sum fun B _ => (g3 j _).2.trans (le_of_eq ?_)
  by_cases k : X n B ∈ U
  · rw [Set.indicator_of_mem k,if_pos k]; simp
  · rw [Set.indicator_of_not_mem k,if_neg k]; simp

end SignLaws.Fix
