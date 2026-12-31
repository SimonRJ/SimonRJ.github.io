import Hopkins.EdgePositive
import Hopkins.EdgeBounds
import Hopkins.EdgeZeroOne

/-!
# The positive radial fluctuation occurs almost surely

At each fixed sufficiently large starting index the finite trial has a
uniform positive probability for all sufficiently long truncations.
Twice applying the lower bound for infinitely many occurrences gives
positive probability for the tail event, so its probability is one.
-/
namespace Hopkins
open Filter MeasureTheory

theorem edge_trials [Palette] {η : ℝ} (hη : |η| = 1) :
    ∀ᶠ t : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      fluctuationProb ≤ model.real {ω | edgeStep < edgeSum η t N ω} := by
  filter_upwards [edge_weight_bounds hη] with t ht
  filter_upwards [ht] with N hN
  exact positive_fluctuation (Finset.Ico t ((2^N)^4)) (edgeWeight η (t^4))
    hN.1 hN.2.1 hN.2.2

theorem edge_probability_lower [Palette] {η : ℝ} (hη : |η| = 1) :
    fluctuationProb ≤ model.real (edgeEvent η) := by
  apply measureReal_frequently_lower
    (E := fun t => {ω | ∃ᶠ N in atTop, edgeStep < edgeSum η t N ω})
    (measurableSet_edgeFreq η) (measurableSet_edgeEvent η)
  filter_upwards [edge_trials hη] with t ht
  exact measureReal_frequently_lower (E := fun N => {ω | edgeStep < edgeSum η t N ω})
    (measurableSet_edgeSum η t) (measurableSet_edgeFreq η t) ht

theorem edge_measure_one [Palette] {η : ℝ} (hη : |η| = 1) :
    model (edgeEvent η) = 1 := by
  refine (edge_zero_one η).resolve_left ?_
  intro he
  have hh := fluctuationProb_pos.trans_le (edge_probability_lower hη)
  rw [Measure.real, he, ENNReal.toReal_zero] at hh
  exact lt_irrefl _ hh

theorem edge_ae [Palette] {η : ℝ} (hη : |η| = 1) : ∀ᵐ ω ∂model, ω ∈ edgeEvent η := by
  rw [ae_iff]
  change model (edgeEvent η)ᶜ = 0
  rw [measure_compl (measurableSet_edgeEvent η) (measure_ne_top _ _),
    edge_measure_one hη, measure_univ, tsub_self]

end Hopkins
