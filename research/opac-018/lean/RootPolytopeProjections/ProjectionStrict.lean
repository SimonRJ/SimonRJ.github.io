import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Strict contraction by a nontrivial orthogonal projection

This is the source of the strict inequality in the factor-two theorem.
-/

namespace RootPolytopeProjections

open RCLike

variable {𝕜 E : Type*}
  [RCLike 𝕜]
  [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E]

theorem strict_norm_starProjection_of_not_mem
    (U : Submodule 𝕜 E) [U.HasOrthogonalProjection]
    {x : E} (hx : x ∉ U) :
    ‖U.starProjection x‖ < ‖x‖ := by
  have hle : ‖U.starProjection x‖ ≤ ‖x‖ :=
    U.norm_orthogonalProjectionOnto_apply_le x
  exact lt_of_le_of_ne hle fun heq =>
    hx ((U.mem_iff_norm_starProjection x).2 heq)

theorem sq_norm_starProjection_lt_of_not_mem
    (U : Submodule 𝕜 E) [U.HasOrthogonalProjection]
    {x : E} (hx : x ∉ U) :
    ‖U.starProjection x‖ ^ 2 < ‖x‖ ^ 2 := by
  have hlt := strict_norm_starProjection_of_not_mem U hx
  nlinarith [norm_nonneg (U.starProjection x), norm_nonneg x]

end RootPolytopeProjections

