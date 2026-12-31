import Contour.AllRatios
import AllParameters

/-! What the comparison for every ratio below one gives for the character
table, now with no hypothesis left. -/
noncomputable section
open Real Filter Topology
namespace OPAC038.Limit

/-- Every fixed ratio strictly between zero and one, every admissible
choice of the rows of Section 2: the comparison of the two constant terms
holds uniformly outside a vanishing share of the columns. -/
theorem comparison_every_ratio {γ : ℝ} (hg : 0 < γ) (hu : γ < 1) {e : ℕ → List ℕ}
    (spec : SectionTwo γ e) : UniformComparison e :=
  prescribed_iff.mp Contour.AllRatios.proposition_two γ hg hu e spec

/-- The share of negative entries of the row tends to `1 - exp (-γ)`. -/
theorem negative_limit {γ : ℝ} (hg : 0 < γ) (hu : γ < 1) {e : ℕ → List ℕ}
    (spec : SectionTwo γ e) :
    Tendsto (fun n => rawShare n (e n)) atTop (𝓝 (1-exp (-γ))) :=
  ((full_consequences Contour.AllRatios.proposition_two).2 γ hg hu e spec).2.2.1

/-- The share of zero entries of the row tends to zero. -/
theorem zero_limit {γ : ℝ} (hg : 0 < γ) (hu : γ < 1) {e : ℕ → List ℕ}
    (spec : SectionTwo γ e) :
    Tendsto (fun n => (vanishing n (e n):ℝ) / Nat.card (SignCharacter.Classes n)) atTop (𝓝 0) :=
  ((full_consequences Contour.AllRatios.proposition_two).2 γ hg hu e spec).2.1

/-- The bound `1 - 1/e` for the largest share of negative entries. -/
theorem maximum_bound :
    1-exp (-1) ≤ liminf rawMax atTop ∧ 1-exp (-1) ≤ liminf nonzeroMax atTop :=
  (full_consequences Contour.AllRatios.proposition_two).1

end OPAC038.Limit
