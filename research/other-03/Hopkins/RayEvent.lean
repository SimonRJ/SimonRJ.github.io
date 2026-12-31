import Hopkins.Perturb
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Measurable detection of a critical point on a prescribed ray

First restrict to samples whose scaled coordinates are bounded. The phase
on the disk is then a pointwise limit of measurable partial sums. Difference
quotients give measurable derivative values. On a compact interval of radii
we detect a critical point by testing for arbitrarily small residuals along
a dense sequence. Finally we exhaust the open interval of radii.
-/
noncomputable section
namespace Hopkins
open Set Filter Topology MeasureTheory

def boundedSamples [Palette] : Set (ℕ → ℝ) :=
  {ω | ∃ C : ℝ, ∀ k : ℕ, ‖exponentialX ω k / k‖ ≤ C}

theorem measurableSet_boundedSamples [Palette] : MeasurableSet boundedSamples := by
  have he : boundedSamples = ⋃ n : ℕ, ⋂ k : ℕ, {ω | ‖exponentialX ω k / k‖ ≤ (n : ℝ)} := by
    ext ω
    simp only [boundedSamples, mem_setOf_eq, mem_iUnion, mem_iInter]
    constructor
    · rintro ⟨C,hC⟩
      exact ⟨⌈C⌉₊, fun k => (hC k).trans (Nat.le_ceil C)⟩
    · rintro ⟨n, hn⟩
      exact ⟨n, hn⟩
  rw [he]
  exact MeasurableSet.iUnion (fun n => MeasurableSet.iInter (fun k =>
    measurableSet_le ((measurable_exponentialX k).div_const (k : ℝ)).norm measurable_const))

private theorem coeff_meas [Palette] (k : ℕ) :
    Measurable (fun ω => limitCoeff (exponentialX ω) 1 k) := by
  by_cases hk : k = 0
  · simp only [limitCoeff, if_pos hk]
    exact measurable_const
  · simp only [limitCoeff, if_neg hk, div_one]
    exact ((measurable_exponentialX k).sub_const _).div_const _

private theorem phase_eval_summable [Palette] {ω : ℕ → ℝ} (hω : ω ∈ boundedSamples)
    {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun k => (limitCoeff (exponentialX ω) 1 k : ℂ) * z ^ k) := by
  obtain ⟨C,hC⟩ := hω
  apply ((summable_geometric_of_lt_one (norm_nonneg _) hz).mul_left (C + 1)).of_norm_bounded
  intro k
  rw [norm_mul, Complex.norm_real, norm_pow]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hk := hC k
  by_cases h : k = 0
  · rw [limitCoeff, if_pos h, norm_zero]
    exact (norm_nonneg _).trans (hk.trans (le_add_of_nonneg_right zero_le_one))
  rw [limitCoeff, if_neg h, div_one, sub_div]
  refine (norm_sub_le _ _).trans (add_le_add hk ?_)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (k:ℝ))]
  exact (div_le_self zero_le_one (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero h)))

theorem measurable_phase_eval [Palette] {z : ℂ} (hz : ‖z‖ < 1) :
    Measurable (boundedSamples.indicator (fun ω => limitPhase (exponentialX ω) 1 z)) := by
  let F (n : ℕ) (ω : ℕ → ℝ) :=
    ∑ k ∈ Finset.range n, (limitCoeff (exponentialX ω) 1 k : ℂ) * z ^ k
  have hm (n : ℕ) : Measurable (F n) :=
    Finset.measurable_sum _ fun k _ =>
      (Complex.measurable_ofReal.comp (coeff_meas k)).mul_const _
  apply measurable_of_tendsto_metrizable (f := fun n => boundedSamples.indicator (F n))
    (fun n => (hm n).indicator measurableSet_boundedSamples)
  apply tendsto_pi_nhds.mpr
  intro ω
  by_cases hω : ω ∈ boundedSamples
  · simp only [indicator_of_mem hω]
    exact (phase_eval_summable hω hz).hasSum.tendsto_sum_nat
  · simp only [indicator_of_not_mem hω]
    exact tendsto_const_nhds

theorem measurable_restricted_deriv [Palette] {g : (ℕ → ℝ) → ℂ → ℂ}
    (h : ∀ w : ℂ, ‖w‖ < 1 → Measurable (boundedSamples.indicator (fun ω => g ω w)))
    (ha : ∀ ω ∈ boundedSamples, AnalyticOnNhd ℂ (g ω) (Metric.ball (0 : ℂ) 1))
    {z : ℂ} (hz : ‖z‖ < 1) :
    Measurable (boundedSamples.indicator (fun ω => deriv (g ω) z)) := by
  let d (n : ℕ) : ℂ := ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
  have hd : Tendsto d atTop (𝓝 (0 : ℂ)) := by
    simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto _).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hne : Tendsto d atTop (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hd,Eventually.of_forall fun n => ?_⟩
    change d n ≠ 0
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hin : ∀ᶠ n in atTop, ‖z + d n‖ < 1 := by
    have he := (hd.const_add z).norm
    rw [add_zero] at he
    exact he.eventually_lt_const hz
  let G (w : ℂ) (ω : ℕ → ℝ) :=
    if ‖w‖ < 1 then boundedSamples.indicator (fun u => g u w) ω
    else 0
  have hm (w : ℂ) : Measurable (G w) := by
    by_cases hw : ‖w‖ < 1
    · simp only [G, if_pos hw]
      exact h w hw
    · simp only [G, if_neg hw]
      exact measurable_const
  apply measurable_of_tendsto_metrizable (f := fun n ω =>
    (d n)⁻¹ * (G (z + d n) ω - G z ω))
    (fun n => ((hm _).sub (hm _)).const_mul _)
  apply tendsto_pi_nhds.mpr
  intro ω
  by_cases hω : ω ∈ boundedSamples
  · rw [indicator_of_mem hω]
    have hf := (ha ω hω z (mem_ball_zero_iff.mpr hz)).differentiableAt
    apply (hf.hasDerivAt.tendsto_slope_zero.comp hne).congr'
    filter_upwards [hin] with n hn
    simp only [Function.comp_apply, G, if_pos hz, if_pos hn, smul_eq_mul,
      indicator_of_mem hω]
  · simp only [G, indicator_of_not_mem hω, ite_self, sub_self, mul_zero]
    exact tendsto_const_nhds

theorem measurable_phase_deriv_eval [Palette] {z : ℂ} (hz : ‖z‖ < 1) :
    Measurable (boundedSamples.indicator
      (fun ω => deriv (limitPhase (exponentialX ω) 1) z)) := by
  apply measurable_restricted_deriv (g := fun ω => limitPhase (exponentialX ω) 1)
    (fun _ hw => measurable_phase_eval hw) _ hz
  rintro ω ⟨C,hC⟩
  exact limitPhase_analytic hC _

/-- An open subset admits a countable compact exhaustion here. -/
theorem sigmaCompact_open {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [LocallyCompactSpace X] {s : Set X} (hs : IsOpen s) : IsSigmaCompact s := by
  letI : LocallyCompactSpace s := hs.locallyCompactSpace
  exact isSigmaCompact_iff_sigmaCompactSpace.mpr (by infer_instance)

/-- Project a zero test over a countable compact exhaustion, using
continuity on the exhaustion and sample-wise measurability at each point. -/
theorem measurableSet_parameter_zero {Ω X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [SecondCountableTopology X] {s : Set X} (hs : IsSigmaCompact s)
    (F : Ω → X → ℝ) (hn : ∀ ω x, x ∈ s → 0 ≤ F ω x)
    (hc : ∀ ω, ContinuousOn (F ω) s)
    (hm : ∀ x ∈ s, Measurable (fun ω => F ω x)) :
    MeasurableSet {ω | ∃ x ∈ s, F ω x = 0} := by
  obtain ⟨K,hK,hcov⟩ := hs
  have hsub (n : ℕ) : K n ⊆ s := hcov ▸ subset_iUnion K n
  have he : {ω | ∃ x ∈ s, F ω x = 0} = ⋃ n : ℕ, {ω | ∃ x ∈ K n, F ω x = 0} := by
    ext ω
    simp only [mem_setOf_eq,mem_iUnion]
    constructor
    · rintro ⟨x,hx,hx'⟩
      rw [← hcov] at hx
      obtain ⟨n,hn'⟩ := mem_iUnion.mp hx
      exact ⟨n,x,hn',hx'⟩
    · rintro ⟨n,x,hx,hx'⟩
      exact ⟨x,hsub n hx,hx'⟩
  rw [he]
  apply MeasurableSet.iUnion
  intro n
  rcases (K n).eq_empty_or_nonempty with he | he
  · simp [he]
  letI : Nonempty (K n) := he.to_subtype
  obtain ⟨a,ha⟩ := TopologicalSpace.exists_dense_seq (K n)
  have eq : {ω | ∃ x ∈ K n, F ω x = 0} =
      ⋂ m : ℕ, ⋃ i : ℕ, {ω | F ω (a i) < 1 / ((m : ℝ) + 1)} := by
    ext ω
    simp only [mem_setOf_eq,mem_iInter,mem_iUnion]
    constructor
    · rintro ⟨x,hx,hx'⟩ m
      have hopen := isOpen_lt ((hc ω).mono (hsub n)).restrict
        (continuous_const (y := (1 / ((m : ℝ) + 1) : ℝ)))
      exact ha.exists_mem_open hopen ⟨⟨x,hx⟩, show F ω x < 1 / ((m : ℝ) + 1) by
        rw [hx']; positivity⟩
    · intro hall
      obtain ⟨x,hx,hmin⟩ := (hK n).exists_isMinOn he ((hc ω).mono (hsub n))
      refine ⟨x,hx,le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat ?_) (hn ω x (hsub n hx))⟩
      intro m
      obtain ⟨i,hi⟩ := hall m
      exact (isMinOn_iff.mp hmin _ (a i).property).trans hi.le
  rw [eq]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun i =>
    measurableSet_lt (hm _ (hsub n (a i).property)) measurable_const

def RayEvent [Palette] (q : ℕ) (ξ : ℂ) : Set (ℕ → ℝ) :=
  boundedSamples ∩ {ω | ∃ r ∈ Ioo (0 : ℝ) 1,
    ((r : ℂ) * ξ) * deriv (limitPhase (exponentialX ω) 1) ((r : ℂ) * ξ) = (q : ℂ)}

theorem mem_rayEvent [Palette] {ω : ℕ → ℝ} (hω : ∃ C : ℝ, ∀ k : ℕ, ‖exponentialX ω k / k‖ ≤ C)
    (q : ℕ) (ξ : ℂ) :
    ω ∈ RayEvent q ξ ↔ ∃ r ∈ Ioo (0 : ℝ) 1,
      ((r : ℂ) * ξ) * deriv (limitPhase (exponentialX ω) 1) ((r : ℂ) * ξ) = (q : ℂ) :=
  ⟨fun h => h.2,fun h => ⟨hω,h⟩⟩

theorem measurableSet_rayEvent [Palette] (q : ℕ) {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    MeasurableSet (RayEvent q ξ) := by
  let z (r : ℝ) := (r : ℂ) * ξ
  have hc : Continuous z := Complex.continuous_ofReal.mul continuous_const
  have hz (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : ‖z r‖ < 1 := by
    rw [show z r = (r : ℂ) * ξ from rfl,norm_mul,hξ,mul_one,
      Complex.norm_real,Real.norm_of_nonneg hr.1.le]
    exact hr.2
  let F (ω : ℕ → ℝ) (r : ℝ) := ‖z r *
    boundedSamples.indicator (fun u => deriv (limitPhase (exponentialX u) 1) (z r)) ω - q‖
  have hmeas : MeasurableSet {ω | ∃ r ∈ Ioo (0 : ℝ) 1, F ω r = 0} := by
    apply measurableSet_parameter_zero (sigmaCompact_open isOpen_Ioo) F
      (fun _ _ _ => norm_nonneg _)
    · intro ω
      by_cases hω : ω ∈ boundedSamples
      · simp only [F,indicator_of_mem hω]
        obtain ⟨C,hC⟩ := hω
        have hd := (limitPhase_analytic hC 1).deriv.continuousOn
        exact (hc.continuousOn.mul (hd.comp hc.continuousOn
          (fun r hr => mem_ball_zero_iff.mpr (hz r hr))) |>.sub continuousOn_const).norm
      · simp only [F,indicator_of_not_mem hω,mul_zero]
        exact continuousOn_const
    · intro r hr
      exact (((measurable_phase_deriv_eval (hz r hr)).const_mul _).sub_const _).norm
  apply (measurableSet_boundedSamples.inter hmeas).congr
  ext ω
  by_cases hω : ω ∈ boundedSamples
  · simp only [RayEvent, mem_inter_iff, mem_setOf_eq, F, indicator_of_mem hω,
      norm_eq_zero, sub_eq_zero, z]
  · simp [RayEvent,hω]

end Hopkins
