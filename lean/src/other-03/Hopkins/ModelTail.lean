import Hopkins.TestLaw
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Vanishing tails in the limiting sequence

For every positive threshold the marginal probabilities form a geometric
series. Borel–Cantelli and a countable sequence of thresholds suffice.
-/

namespace Hopkins
open MeasureTheory Real Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ → ℝ}

/-- Marginal survival probability at a positive index. -/
theorem ExpLaw.marginal (h : ExpLaw μ X) {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 ≤ a) :
    μ.real {ω | a ≤ X ω k} = exp (-a) ^ k := by
  have t := h.2.2 {k} (by simpa using hk) (fun _ => a) (by simp [ha])
  simpa only [Finset.mem_singleton, forall_eq, Finset.sum_singleton, ← Real.exp_nat_mul, mul_neg] using t

/-- The empty set of coordinates forces total mass one. -/
theorem ExpLaw.isProbabilityMeasure (h : ExpLaw μ X) : IsProbabilityMeasure μ := by
  constructor
  apply (ENNReal.toReal_eq_one_iff _).mp
  simpa [Measure.real] using h.2.2 ∅ (by simp) (fun _ => 0) (by simp)

theorem ExpLaw.ae_eventually_lt (h : ExpLaw μ X) {a : ℝ} (ha : 0 < a) :
    ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, X ω k < a := by
  letI := h.isProbabilityMeasure
  let E (k : ℕ) := {ω | 0 < k ∧ a ≤ X ω k}
  have hb (k : ℕ) : μ (E k) ≤ ENNReal.ofReal (exp (-a) ^ k) := by
    by_cases hk : 0 < k
    · rw [← h.marginal hk ha.le, ofReal_measureReal]
      exact measure_mono fun _ hω => hω.2
    · simp [E, hk]
  have hs := summable_geometric_of_lt_one (exp_pos (-a)).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos ha))
  have hf : (∑' k, μ (E k)) ≠ ⊤ := by
    have ht := ENNReal.tsum_le_tsum hb
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => pow_nonneg (exp_pos _).le k) hs] at ht
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht
  filter_upwards [ae_eventually_not_mem hf] with ω hω
  filter_upwards [hω, eventually_gt_atTop (0 : ℕ)] with k hωk hk
  exact lt_of_not_ge fun hge => hωk ⟨hk, hge⟩

/-- Almost surely the sequence of normalized limiting multiplicities tends to zero. -/
theorem ExpLaw.ae_tendsto_zero (h : ExpLaw μ X) :
    ∀ᵐ ω ∂μ, Tendsto (X ω) atTop (𝓝 0) := by
  have hc : ∀ᵐ ω ∂μ, ∀ j : ℕ, ∀ᶠ k in atTop, X ω k < 1 / ((j : ℝ) + 1) :=
    ae_all_iff.mpr fun _ => h.ae_eventually_lt (by positivity)
  filter_upwards [hc] with ω hω
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  filter_upwards [hω j, eventually_gt_atTop (0 : ℕ)] with k hk hk'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h.2.1 ω k hk')]
  exact hk.trans hj

/-- In particular a finite sample-dependent upper bound exists. -/
theorem ExpLaw.ae_bounded (h : ExpLaw μ X) :
    ∀ᵐ ω ∂μ, ∃ C : ℝ, ∀ k, X ω k ≤ C := by
  filter_upwards [h.ae_tendsto_zero] with ω hω
  obtain ⟨C, hC⟩ := hω.bddAbove_range
  exact ⟨C, fun k => hC (Set.mem_range_self k)⟩

end Hopkins
