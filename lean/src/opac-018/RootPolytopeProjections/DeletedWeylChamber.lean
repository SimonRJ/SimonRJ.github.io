import RootPolytopeProjections.DeletedParabolicAction

/-!
# An antidominant representative in a deleted Weyl orbit

The proof minimizes a strictly decreasing linear height on the finite Weyl
orbit.  It is the chamber-normalization step used by the direct global proof.
-/

namespace RootPolytopeProjections

open Module
open scoped BigOperators InnerProductSpace

variable {ι E : Type*}
  [Fintype ι]
  [Nonempty ι]
  [DecidableEq ι]
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable (Φ : EuclideanRootSystem ι E) (b : Φ.pairing.Base)

noncomputable def EuclideanRootSystem.deletedWeylHeightVector
    (α : b.support) : Φ.deletedSubspace b α :=
  ∑ i : Φ.deletedIndex b α, Φ.deletedSimpleDualBasis b α i

omit [Nonempty ι] in
theorem EuclideanRootSystem.inner_deletedSimple_deletedWeylHeightVector
    (α : b.support) (i : Φ.deletedIndex b α) :
    ⟪Φ.deletedSimpleBasis b α i, Φ.deletedWeylHeightVector b α⟫_ℝ = 1 := by
  rw [EuclideanRootSystem.deletedWeylHeightVector, inner_sum]
  rw [Finset.sum_eq_single i]
  · rw [real_inner_comm, Φ.inner_deletedDual_deletedSimple b α i i]
    simp
  · intro j hj hji
    rw [real_inner_comm, Φ.inner_deletedDual_deletedSimple b α j i]
    rw [if_neg (Ne.symm hji)]
  · simp

omit [Nonempty ι] in
theorem EuclideanRootSystem.deletedSimpleReflection_decreases_height
    (α : b.support) (i : Φ.deletedIndex b α)
    (x : Φ.deletedSubspace b α)
    (hpos : 0 < ⟪x, Φ.deletedSimpleBasis b α i⟫_ℝ) :
    ⟪Φ.deletedRootRep b α (Φ.deletedWeylOfIdx b α i) x,
        Φ.deletedWeylHeightVector b α⟫_ℝ <
      ⟪x, Φ.deletedWeylHeightVector b α⟫_ℝ := by
  have hnorm : 0 < ‖Φ.pairing.root (i : b.support)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (Φ.pairing.ne_zero (i : b.support)))
  have hmul := Φ.coroot_apply_mul_root_normSq b (i : b.support) (x : E)
  have hinner : 0 < ⟪(x : E), Φ.pairing.root (i : b.support)⟫_ℝ := by
    simpa only [Submodule.coe_inner,
      Φ.deletedSimpleBasis_coe_apply b α i] using hpos
  have hcoroot : 0 < Φ.pairing.coroot' (i : b.support) (x : E) := by
    nlinarith
  have hrootHeight :
      ⟪Φ.pairing.root (i : b.support),
        (Φ.deletedWeylHeightVector b α : E)⟫_ℝ = 1 := by
    simpa only [Submodule.coe_inner,
      Φ.deletedSimpleBasis_coe_apply b α i] using
        Φ.inner_deletedSimple_deletedWeylHeightVector b α i
  change ⟪Φ.pairing.reflection (i : b.support) (x : E),
      (Φ.deletedWeylHeightVector b α : E)⟫_ℝ <
    ⟪(x : E), (Φ.deletedWeylHeightVector b α : E)⟫_ℝ
  rw [Φ.pairing.reflection_apply, inner_sub_left,
    real_inner_smul_left, hrootHeight, mul_one]
  linarith

omit [Nonempty ι] in
theorem EuclideanRootSystem.exists_deletedWeyl_antidominant
    (α : b.support) (x : Φ.deletedSubspace b α) :
    ∃ g : Φ.deletedWeylSubgroup b α,
      ∀ i : Φ.deletedIndex b α,
        ⟪Φ.deletedRootRep b α g x,
          Φ.deletedSimpleBasis b α i⟫_ℝ ≤ 0 := by
  letI : Φ.pairing.IsRootSystem := Φ.isRootSystem
  letI : Finite Φ.pairing.weylGroup :=
    Finite.of_injective Φ.pairing.weylGroupToPerm
      (Φ.weylGroupToPerm_injective b)
  letI : Fintype (Φ.deletedWeylSubgroup b α) := Fintype.ofFinite _
  let height : Φ.deletedWeylSubgroup b α → ℝ := fun g =>
    ⟪Φ.deletedRootRep b α g x, Φ.deletedWeylHeightVector b α⟫_ℝ
  obtain ⟨g, hg, hmin⟩ := Finset.exists_min_image Finset.univ height
    Finset.univ_nonempty
  refine ⟨g, fun i => ?_⟩
  by_contra! hpos
  let r := Φ.deletedWeylOfIdx b α i
  have hle := hmin (r * g) (Finset.mem_univ _)
  have hdecrease := Φ.deletedSimpleReflection_decreases_height b α i
    (Φ.deletedRootRep b α g x) hpos
  apply (not_lt_of_ge hle)
  change height (r * g) < height g
  dsimp only [height]
  rw [map_mul]
  change ⟪Φ.deletedRootRep b α r (Φ.deletedRootRep b α g x),
      Φ.deletedWeylHeightVector b α⟫_ℝ <
    ⟪Φ.deletedRootRep b α g x, Φ.deletedWeylHeightVector b α⟫_ℝ
  exact hdecrease

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] [FiniteDimensional ℝ E] in
theorem EuclideanRootSystem.deletedRootRep_mem_deletedRootSet
    (α : b.support) (g : Φ.deletedWeylSubgroup b α)
    {x : Φ.deletedSubspace b α} (hx : x ∈ Φ.deletedRootSet b α) :
    Φ.deletedRootRep b α g x ∈ Φ.deletedRootSet b α := by
  change ((Φ.deletedRootRep b α g x : Φ.deletedSubspace b α) : E) ∈ Φ.rootSet
  rcases hx with ⟨i, hi⟩
  have hxroot : (x : E) = Φ.pairing.root i := hi.symm
  change (g : Φ.pairing.weylGroup) • (x : E) ∈ Φ.rootSet
  rw [hxroot]
  exact Φ.weylGroupRootRep_root_mem_rootSet (g : Φ.pairing.weylGroup) i

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] [FiniteDimensional ℝ E] in
theorem EuclideanRootSystem.deletedRootRep_mem_deletedRootPolytope
    (α : b.support) (g : Φ.deletedWeylSubgroup b α)
    {x : Φ.deletedSubspace b α}
    (hx : x ∈ Φ.deletedRootPolytope b α) :
    Φ.deletedRootRep b α g x ∈ Φ.deletedRootPolytope b α := by
  refine convexHull_min (𝕜 := ℝ)
    (t := {y | Φ.deletedRootRep b α g y ∈
      Φ.deletedRootPolytope b α}) ?_ ?_ hx
  · intro y hy
    exact subset_convexHull ℝ (Φ.deletedRootSet b α)
      (Φ.deletedRootRep_mem_deletedRootSet b α g hy)
  · exact (convex_convexHull ℝ (Φ.deletedRootSet b α)).linear_preimage
      (Φ.deletedRootRep b α g)

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] [FiniteDimensional ℝ E] in
theorem EuclideanRootSystem.gauge_deletedRootPolytope_deletedRootRep
    (α : b.support) (g : Φ.deletedWeylSubgroup b α)
    (x : Φ.deletedSubspace b α) :
    gauge (Φ.deletedRootPolytope b α) (Φ.deletedRootRep b α g x) =
      gauge (Φ.deletedRootPolytope b α) x := by
  rw [gauge_def', gauge_def']
  congr 1
  ext r
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨hr, hx⟩
    refine ⟨hr, ?_⟩
    have hmap := Φ.deletedRootRep_mem_deletedRootPolytope b α g⁻¹ hx
    simpa using hmap
  · rintro ⟨hr, hx⟩
    refine ⟨hr, ?_⟩
    have hmap := Φ.deletedRootRep_mem_deletedRootPolytope b α g hx
    simpa using hmap

end RootPolytopeProjections
