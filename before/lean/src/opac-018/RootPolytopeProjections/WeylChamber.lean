import RootPolytopeProjections.FundamentalWeightBound

/-!
# Antidominant representatives in finite Weyl orbits

This is the full-root-system version of the deleted-subsystem chamber lemma.
-/

namespace RootPolytopeProjections

open Module Set
open scoped BigOperators InnerProductSpace

variable {ι E : Type*}
  [Fintype ι]
  [Nonempty ι]
  [DecidableEq ι]
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable (Φ : EuclideanRootSystem ι E) (b : Φ.pairing.Base)

noncomputable def EuclideanRootSystem.weylHeightVector : E :=
  ∑ i : b.support, Φ.simpleRootDualBasis b i

omit [Nonempty ι] in
theorem EuclideanRootSystem.inner_simpleRoot_weylHeightVector
    (i : b.support) :
    ⟪Φ.pairing.root i, Φ.weylHeightVector b⟫_ℝ = 1 := by
  rw [EuclideanRootSystem.weylHeightVector, inner_sum]
  rw [Finset.sum_eq_single i]
  · rw [real_inner_comm, Φ.inner_simpleRootDualBasis_simpleRootBasis b i i]
    simp
  · intro j hj hji
    rw [real_inner_comm, Φ.inner_simpleRootDualBasis_simpleRootBasis b j i]
    rw [if_neg (Ne.symm hji)]
  · simp

omit [Nonempty ι] in
theorem EuclideanRootSystem.simpleReflection_decreases_weylHeight
    (i : b.support) (x : E)
    (hpos : 0 < ⟪x, Φ.pairing.root i⟫_ℝ) :
    ⟪Φ.pairing.reflection i x, Φ.weylHeightVector b⟫_ℝ <
      ⟪x, Φ.weylHeightVector b⟫_ℝ := by
  have hnorm : 0 < ‖Φ.pairing.root i‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (Φ.pairing.ne_zero i))
  have hmul := Φ.coroot_apply_mul_root_normSq b i x
  have hcoroot : 0 < Φ.pairing.coroot' i x := by
    nlinarith
  rw [Φ.pairing.reflection_apply, inner_sub_left,
    real_inner_smul_left, Φ.inner_simpleRoot_weylHeightVector b i, mul_one]
  linarith

omit [Nonempty ι] in
theorem EuclideanRootSystem.exists_weyl_antidominant (x : E) :
    ∃ g : Φ.pairing.weylGroup,
      ∀ i : b.support,
        ⟪Φ.pairing.weylGroupRootRep g x, Φ.pairing.root i⟫_ℝ ≤ 0 := by
  letI : Φ.pairing.IsRootSystem := Φ.isRootSystem
  letI : Finite Φ.pairing.weylGroup :=
    Finite.of_injective Φ.pairing.weylGroupToPerm
      (Φ.weylGroupToPerm_injective b)
  letI : Fintype Φ.pairing.weylGroup := Fintype.ofFinite _
  let height : Φ.pairing.weylGroup → ℝ := fun g =>
    ⟪Φ.pairing.weylGroupRootRep g x, Φ.weylHeightVector b⟫_ℝ
  obtain ⟨g, hg, hmin⟩ := Finset.exists_min_image Finset.univ height
    Finset.univ_nonempty
  refine ⟨g, fun i => ?_⟩
  by_contra! hpos
  let r := RootPairing.weylGroup.ofIdx Φ.pairing i
  have hle := hmin (r * g) (Finset.mem_univ _)
  have hdecrease := Φ.simpleReflection_decreases_weylHeight b i
    (Φ.pairing.weylGroupRootRep g x) hpos
  apply (not_lt_of_ge hle)
  change height (r * g) < height g
  dsimp only [height]
  rw [map_mul]
  change ⟪Φ.pairing.reflection i (Φ.pairing.weylGroupRootRep g x),
      Φ.weylHeightVector b⟫_ℝ <
    ⟪Φ.pairing.weylGroupRootRep g x, Φ.weylHeightVector b⟫_ℝ
  exact hdecrease

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] [FiniteDimensional ℝ E] in
theorem EuclideanRootSystem.weylGroupRootRep_mem_rootPolytope
    (g : Φ.pairing.weylGroup) {x : E} (hx : x ∈ Φ.rootPolytope) :
    Φ.pairing.weylGroupRootRep g x ∈ Φ.rootPolytope := by
  refine convexHull_min (𝕜 := ℝ)
    (t := {y | Φ.pairing.weylGroupRootRep g y ∈ Φ.rootPolytope}) ?_ ?_ hx
  · rintro _ ⟨i, rfl⟩
    exact subset_convexHull ℝ Φ.rootSet
      (Φ.weylGroupRootRep_root_mem_rootSet g i)
  · exact (convex_convexHull ℝ Φ.rootSet).linear_preimage
      (Φ.pairing.weylGroupRootRep g)

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] [FiniteDimensional ℝ E] in
theorem EuclideanRootSystem.gauge_rootPolytope_weylGroupRootRep
    (g : Φ.pairing.weylGroup) (x : E) :
    gauge Φ.rootPolytope (Φ.pairing.weylGroupRootRep g x) =
      gauge Φ.rootPolytope x := by
  rw [gauge_def', gauge_def']
  congr 1
  ext r
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨hr, hx⟩
    refine ⟨hr, ?_⟩
    have hmap := Φ.weylGroupRootRep_mem_rootPolytope g⁻¹ hx
    simpa using hmap
  · rintro ⟨hr, hx⟩
    refine ⟨hr, ?_⟩
    have hmap := Φ.weylGroupRootRep_mem_rootPolytope g hx
    simpa using hmap

end RootPolytopeProjections
