import Hopkins.Phases
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Algebra.Ring.Real

/-!
Selecting fixed offsets without a measurable choice of saddles.

The proof uses continuity from below for a sequence of tail intersections.
Then we use pairwise disjointness of the exceptional sets on a long finite block.
-/
namespace Hopkins
open MeasureTheory Filter Topology
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- An almost sure inclusion in the eventual events gives a strict lower bound.
It suffices to work with outer measures, even for the source set. -/
theorem eventual_lower {S : Set Ω} {E : ℕ → Set Ω} {b : ℝ}
    (hl : b < μ.real S)
    (h : ∀ᵐ ω ∂μ, ω ∈ S → ∀ᶠ n in atTop, ω ∈ E n) :
    ∀ᶠ n in atTop, b < μ.real (E n) := by
  let A (n : ℕ) : Set Ω := {ω | ∀ k ≥ n, ω ∈ E k}
  have hm : Monotone A := by
    intro m n hmn ω hw k hk
    exact hw k (hmn.trans hk)
  have hsub : S ≤ᵐ[μ] (⋃ n, A n) := by
    filter_upwards [h] with ω hw
    intro hω
    exact Set.mem_iUnion.mpr (eventually_atTop.1 (hw hω))
  have hμ : μ.real S ≤ μ.real (⋃ n, A n) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  have ht : Tendsto (fun n => μ.real (A n)) atTop (𝓝 (μ.real (⋃ n, A n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop hm)
  filter_upwards [ht.eventually (lt_mem_nhds (hl.trans_le hμ))] with n hn
  exact lt_of_lt_of_le hn (measureReal_mono (by intro ω hw; exact hw n le_rfl))

/-- At most one missed index in the window of length J starting at a. -/
def Window (E : ℕ → Set Ω) (J a : ℕ) : Set Ω :=
  ⋂ i ∈ Finset.Ico a (a+J), ⋂ j ∈ Finset.Ico a (a+J), ⋂ (_ : i ≠ j), (E i ∪ E j)

theorem window_measurable (E : ℕ → Set Ω) (he : ∀ i, MeasurableSet (E i))
    (J a : ℕ) : MeasurableSet (Window E J a) := by
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => (he i).union (he j)

omit [IsProbabilityMeasure μ] in
theorem window_ae {S : Set Ω} {E : ℕ → Set Ω} (J : ℕ) (hJ : 0 < J)
    (h : ∀ᵐ ω ∂μ, ω ∈ S → ∃ z : ℂ, Nonresonant z ∧ ∀ L, Good z L → ω ∈ E L) :
    ∀ᵐ ω ∂μ, ω ∈ S → ∀ᶠ a in atTop, ω ∈ Window E J a := by
  filter_upwards [h] with ω hw
  intro hω
  obtain ⟨z, hz, hgood⟩ := hw hω
  obtain ⟨N,hN⟩ := offset_spacing z hz J hJ
  refine eventually_atTop.2 ⟨N, ?_⟩
  intro a ha
  simp only [Window, Set.mem_iInter, Set.mem_union]
  intro i hi j hj hij
  by_cases hgi : Good z i
  · exact Or.inl (hgood i hgi)
  by_cases hgj : Good z j
  · exact Or.inr (hgood j hgj)
  exact (hij (hN a ha i hi j hj hgi hgj)).elim

/-- A single deterministic L works. It can be taken above any prescribed lower cutoff. -/
theorem common_offset {S : Set Ω} {E : ℕ → Set Ω} {b : ℝ}
    (he : ∀ i, MeasurableSet (E i)) (hl : b < μ.real S)
    (h : ∀ᵐ ω ∂μ, ω ∈ S → ∃ z : ℂ, Nonresonant z ∧ ∀ L, Good z L → ω ∈ E L)
    (K : ℕ) : ∃ L ≥ K, b < μ.real (E L) := by
  obtain ⟨d,hbd,hds⟩ := exists_between hl
  have hp : 0 < d-b := sub_pos.mpr hbd
  obtain ⟨J,hJ⟩ := exists_nat_gt (1/(d-b))
  have hj : 0 < J := Nat.cast_pos.mp (lt_trans (by positivity) hJ)
  have hj' : 1 < (J : ℝ) * (d-b) := (div_lt_iff₀ hp).mp hJ
  obtain ⟨a, ha, hw⟩ := ((eventually_ge_atTop K).and
    (eventual_lower hds (window_ae J hj h))).exists
  let I := Finset.Ico a (a+J)
  let B (i : ℕ) := Window E J a \ E i
  have hdis : Set.PairwiseDisjoint (↑I) B := by
    intro i hi j hj hij
    apply Set.disjoint_left.2
    rintro ω ⟨hw',hni⟩ ⟨_,hnj⟩
    simp only [Window, Set.mem_iInter, Set.mem_union] at hw'
    exact (hw' i hi j hj hij).elim hni hnj
  have hu : (∑ i ∈ I, μ.real (B i)) ≤ 1 := by
    rw [← measureReal_univ_eq_one (μ := μ)]
    apply sum_measureReal_le_measureReal_univ _ hdis
    exact fun i _ => (window_measurable E he J a).diff (he i)
  by_contra! hb
  have low : (∑ _i ∈ I, (d-b)) ≤ ∑ i ∈ I, μ.real (B i) := by
    apply Finset.sum_le_sum
    intro i hi
    have hbi := hb i (ha.trans (Finset.mem_Ico.mp hi).1)
    exact (sub_le_sub hw.le hbi).trans (le_measureReal_diff (μ := μ))
  have hc : I.card = J := by simp [I]
  rw [Finset.sum_const, hc, nsmul_eq_mul] at low
  exact (not_le_of_gt hj') (low.trans hu)

end Hopkins
