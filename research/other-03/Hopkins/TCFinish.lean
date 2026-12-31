import Hopkins.TCCellDCT
import Hopkins.TailSchurDCT
import Hopkins.TCBoxPermute
import Hopkins.TCCanonicalLimit
import Hopkins.TCPatternEndpoint

/-!
# Completion of the eight-variable tail estimate

The canonical balanced density has the required integral. Within-cluster
symmetry accounts for all forty balanced choices, and a common quadratic
descent on the contours controls every cell and the exterior. No tail
estimate is assumed in the extremal consequences below. They still
require the separate core pattern estimate.
-/

noncomputable section
namespace Hopkins
open Filter Topology Set

theorem cell_estimates [Palette] : CellEstimates := by
  intro q hq L hL j hj x u v m hm f hf hl a b z w d h t s ρ R D δ
    ht hs ht' hs' ha hb _ hρ hR hD hδ hc
  obtain ⟨ε,he⟩ := tc_separated_exists ht hs ht' hs'
  obtain ⟨g,hg,hg'⟩ := h.tc_canonical hq hL hj hm hl ht hs ha hb
  have hV := tcSpeeds_pos h.left h.right ht hs ha hb
  refine ⟨ε,tcSpeeds h.left.curve h.right.curve t s,tcCanonical,g,he,hV,
    tcCanonical_mem.1,tcCanonical_mem.2,hg,hg',?_⟩
  intro p hp
  obtain ⟨hdom,hzero⟩ := h.cell_collision_bound hq hL hj hm hf hl hc hρ hR hD hδ he hp hV
  exact ⟨hdom,hzero,fun hbal => Eventually.of_forall (h.cell_balanced hL hp hbal t s ε)⟩

theorem tail_estimate [Palette] : TailEstimate := tail_estimate_of_cells cell_estimates

attribute [local instance] Palette.one in
theorem trace_limit_of_pattern_estimate (hp : PatternEstimate) :
    Tendsto traceMaximum atTop (𝓝 1) :=
  trace_limit_of_patterns hp tail_estimate

attribute [local instance] Palette.one in
theorem exceeds_of_pattern_estimate (hp : PatternEstimate) :
    ∀ᶠ n in atTop, 1 - 1 / Real.exp 1 < traceMaximum n :=
  exceeds_of_separate (core_estimate_of_patterns hp) tail_estimate

attribute [local instance] Palette.one in
theorem supremum_of_pattern_estimate (hp : PatternEstimate) :
    IsLUB degreeMaxima 1 ∧ sSup degreeMaxima = 1 ∧ 1 ∉ degreeMaxima :=
  supremum_of_patterns hp tail_estimate

end Hopkins
