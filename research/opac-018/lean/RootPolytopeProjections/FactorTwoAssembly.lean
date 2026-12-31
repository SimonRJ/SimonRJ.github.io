import RootPolytopeProjections.CoreInequality
import RootPolytopeProjections.ProjectionStrict

/-!
# Exact assembly of the strict factor-two estimate

This theorem is an intermediate producer, not the root-system publication
endpoint.  Its hypotheses are the exact identities supplied in the paper by
the deleted-simple-root projection and the component gauge bound.
-/

namespace RootPolytopeProjections

open scoped BigOperators

variable {E : Type*}
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

theorem factorTwo_of_exact_projection_data
    {ι : Type*} [Fintype ι]
    (U : Submodule ℝ E) [U.HasOrthogonalProjection]
    (α : E) (d r : ℝ) (s h : ι → ℝ)
    (hαU : α ∉ U)
    (hd : 0 < d)
    (hs : ∀ i, s i = 0 ∨ 1 ≤ s i)
    (hh : ∀ i, 0 ≤ h i)
    (hαnorm : ‖α‖ ^ 2 = 2 * d)
    (hprojNorm : ‖U.starProjection α‖ ^ 2 = d ^ 2 * ∑ i, (s i) ^ 2 * h i)
    (hr : r ≤ d * ∑ i, s i * h i) :
    r < 2 := by
  have hstrict : ‖U.starProjection α‖ ^ 2 < ‖α‖ ^ 2 :=
    sq_norm_starProjection_lt_of_not_mem U hαU
  have hquadratic : d * ∑ i, (s i) ^ 2 * h i < 2 := by
    nlinarith [hprojNorm, hαnorm]
  have hlinear : d * ∑ i, s i * h i < 2 :=
    weighted_linear_lt_two_of_quadratic d s h hd.le hs hh hquadratic
  exact lt_of_le_of_lt hr hlinear

theorem factorTwo_of_projection_norm_lower_data
    {ι : Type*} [Fintype ι]
    (U : Submodule ℝ E) [U.HasOrthogonalProjection]
    (α : E) (d r : ℝ) (s h : ι → ℝ)
    (hαU : α ∉ U)
    (hd : 0 < d)
    (hs : ∀ i, s i = 0 ∨ 1 ≤ s i)
    (hh : ∀ i, 0 ≤ h i)
    (hαnorm : ‖α‖ ^ 2 = 2 * d)
    (hprojLower : d ^ 2 * ∑ i, (s i) ^ 2 * h i ≤
      ‖U.starProjection α‖ ^ 2)
    (hr : r ≤ d * ∑ i, s i * h i) :
    r < 2 := by
  have hstrict : ‖U.starProjection α‖ ^ 2 < ‖α‖ ^ 2 :=
    sq_norm_starProjection_lt_of_not_mem U hαU
  have hquadratic : d * ∑ i, (s i) ^ 2 * h i < 2 := by
    nlinarith [hprojLower, hαnorm]
  have hlinear : d * ∑ i, s i * h i < 2 :=
    weighted_linear_lt_two_of_quadratic d s h hd.le hs hh hquadratic
  exact lt_of_le_of_lt hr hlinear

end RootPolytopeProjections
