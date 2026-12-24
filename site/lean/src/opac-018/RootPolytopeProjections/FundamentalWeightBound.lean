import RootPolytopeProjections.ParabolicWeyl

/-!
# The classification-free fundamental-weight gauge bound

This file instantiates the generic orbit-average theorem with the actual
maximal parabolic Weyl subgroup and the maximal-height positive root.  It is
the root-system content of Lemma 3.1 in the manuscript.
-/

namespace RootPolytopeProjections

open Set
open scoped InnerProductSpace Pointwise

variable {ι E : Type*}
  [Fintype ι]
  [Nonempty ι]
  [DecidableEq ι]
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable (Φ : EuclideanRootSystem ι E) (b : Φ.pairing.Base)

omit [Nonempty ι] in
theorem EuclideanRootSystem.fundamentalWeight_gauge_le_simpleRootAverage
    (i : b.support) :
    gauge Φ.rootPolytope (Φ.fundamentalWeight b i) ≤
      Φ.rootLengthHalf i * ‖Φ.simpleRootDualBasis b i‖ ^ 2 := by
  letI : Φ.pairing.IsRootSystem := Φ.isRootSystem
  letI : Φ.pairing.IsCrystallographic := Φ.isCrystallographic
  letI : Φ.pairing.IsReduced := Φ.isReduced
  letI : Finite Φ.pairing.weylGroup :=
    Finite.of_injective Φ.pairing.weylGroupToPerm
      (Φ.weylGroupToPerm_injective b)
  letI : Fintype (Φ.parabolicWeylSubgroup b i) := Fintype.ofFinite _
  have hinner :
      ⟪Φ.pairing.root i, Φ.fundamentalWeight b i⟫_ℝ =
        1 * Φ.rootLengthHalf i := by
    rw [real_inner_comm, Φ.inner_fundamentalWeight_simpleRoot b i i]
    simp
  calc
    gauge Φ.rootPolytope (Φ.fundamentalWeight b i) ≤
        ‖Φ.fundamentalWeight b i‖ ^ 2 / (1 * Φ.rootLengthHalf i) := by
      refine gauge_le_normSq_div_of_orbit_average_data
        Φ.rootPolytope (convex_convexHull ℝ Φ.rootSet)
        (Φ.parabolicRootRep b i)
        (Φ.pairing.root i)
        (Φ.fundamentalWeight b i)
        1 (Φ.rootLengthHalf i)
        (Φ.fundamentalWeight_ne_zero b i)
        one_pos (Φ.rootLengthHalf_pos i)
        (Φ.parabolicRootRep_fundamentalWeight_fixed b i)
        (Φ.parabolicRootRep_inner b i)
        (Φ.parabolicFixed_mem_span_fundamentalWeight b i)
        ?_ hinner
      intro g
      exact subset_convexHull ℝ Φ.rootSet
        (Φ.parabolicRootRep_root_mem_rootSet b i g i)
    _ = Φ.rootLengthHalf i * ‖Φ.simpleRootDualBasis b i‖ ^ 2 := by
      have hd : 0 < Φ.rootLengthHalf i := Φ.rootLengthHalf_pos i
      rw [EuclideanRootSystem.fundamentalWeight, norm_smul,
        Real.norm_eq_abs, abs_of_pos hd]
      field_simp [ne_of_gt hd]

omit [Nonempty ι] in
theorem EuclideanRootSystem.fundamentalWeight_mem_simpleRootAverage_smul
    (i : b.support) :
    Φ.fundamentalWeight b i ∈
      (Φ.rootLengthHalf i * ‖Φ.simpleRootDualBasis b i‖ ^ 2) •
        Φ.rootPolytope := by
  letI : Φ.pairing.IsRootSystem := Φ.isRootSystem
  letI : Φ.pairing.IsCrystallographic := Φ.isCrystallographic
  letI : Φ.pairing.IsReduced := Φ.isReduced
  letI : Finite Φ.pairing.weylGroup :=
    Finite.of_injective Φ.pairing.weylGroupToPerm
      (Φ.weylGroupToPerm_injective b)
  letI : Fintype (Φ.parabolicWeylSubgroup b i) := Fintype.ofFinite _
  have hinner :
      ⟪Φ.pairing.root i, Φ.fundamentalWeight b i⟫_ℝ =
        1 * Φ.rootLengthHalf i := by
    rw [real_inner_comm, Φ.inner_fundamentalWeight_simpleRoot b i i]
    simp
  have hmem := mem_inv_smul_of_orbit_average_data
    Φ.rootPolytope (convex_convexHull ℝ Φ.rootSet)
    (Φ.parabolicRootRep b i)
    (Φ.pairing.root i)
    (Φ.fundamentalWeight b i)
    1 (Φ.rootLengthHalf i)
    (Φ.fundamentalWeight_ne_zero b i)
    one_pos (Φ.rootLengthHalf_pos i)
    (Φ.parabolicRootRep_fundamentalWeight_fixed b i)
    (Φ.parabolicRootRep_inner b i)
    (Φ.parabolicFixed_mem_span_fundamentalWeight b i)
    (fun g => subset_convexHull ℝ Φ.rootSet
      (Φ.parabolicRootRep_root_mem_rootSet b i g i))
    hinner
  have hd : 0 < Φ.rootLengthHalf i := Φ.rootLengthHalf_pos i
  have hcoef :
      (1 * Φ.rootLengthHalf i / ‖Φ.fundamentalWeight b i‖ ^ 2)⁻¹ =
        Φ.rootLengthHalf i * ‖Φ.simpleRootDualBasis b i‖ ^ 2 := by
    rw [EuclideanRootSystem.fundamentalWeight, norm_smul,
      Real.norm_eq_abs, abs_of_pos hd]
    field_simp [ne_of_gt hd, (Φ.simpleRootDualBasis b).ne_zero i]
  rw [← hcoef]
  exact hmem

theorem EuclideanRootSystem.fundamentalWeight_gauge_le_normSq_div
    [Φ.pairing.IsIrreducible] (i : b.support) :
    gauge Φ.rootPolytope (Φ.fundamentalWeight b i) ≤
      ‖Φ.fundamentalWeight b i‖ ^ 2 /
        ((Φ.highestRootCoefficient b i : ℝ) * Φ.rootLengthHalf i) := by
  letI : Φ.pairing.IsRootSystem := Φ.isRootSystem
  letI : Φ.pairing.IsCrystallographic := Φ.isCrystallographic
  letI : Φ.pairing.IsReduced := Φ.isReduced
  letI : Finite Φ.pairing.weylGroup :=
    Finite.of_injective Φ.pairing.weylGroupToPerm
      (Φ.weylGroupToPerm_injective b)
  letI : Fintype (Φ.parabolicWeylSubgroup b i) := Fintype.ofFinite _
  refine gauge_le_normSq_div_of_orbit_average_data
    Φ.rootPolytope (convex_convexHull ℝ Φ.rootSet)
    (Φ.parabolicRootRep b i)
    (Φ.pairing.root (Φ.highestRootIndex b))
    (Φ.fundamentalWeight b i)
    (Φ.highestRootCoefficient b i : ℝ)
    (Φ.rootLengthHalf i)
    (Φ.fundamentalWeight_ne_zero b i)
    ?_ (Φ.rootLengthHalf_pos i)
    (Φ.parabolicRootRep_fundamentalWeight_fixed b i)
    (Φ.parabolicRootRep_inner b i)
    (Φ.parabolicFixed_mem_span_fundamentalWeight b i)
    ?_ (Φ.inner_highestRoot_fundamentalWeight b i)
  · exact_mod_cast Φ.highestRootCoefficient_pos b i
  · intro g
    exact subset_convexHull ℝ Φ.rootSet
      (Φ.parabolicRootRep_root_mem_rootSet b i g (Φ.highestRootIndex b))

theorem EuclideanRootSystem.fundamentalWeight_mem_rootPolytope_smul
    [Φ.pairing.IsIrreducible] (i : b.support) :
    Φ.fundamentalWeight b i ∈
      (((Φ.highestRootCoefficient b i : ℝ) * Φ.rootLengthHalf i /
        ‖Φ.fundamentalWeight b i‖ ^ 2)⁻¹) • Φ.rootPolytope := by
  letI : Φ.pairing.IsRootSystem := Φ.isRootSystem
  letI : Φ.pairing.IsCrystallographic := Φ.isCrystallographic
  letI : Φ.pairing.IsReduced := Φ.isReduced
  letI : Finite Φ.pairing.weylGroup :=
    Finite.of_injective Φ.pairing.weylGroupToPerm
      (Φ.weylGroupToPerm_injective b)
  letI : Fintype (Φ.parabolicWeylSubgroup b i) := Fintype.ofFinite _
  refine mem_inv_smul_of_orbit_average_data
    Φ.rootPolytope (convex_convexHull ℝ Φ.rootSet)
    (Φ.parabolicRootRep b i)
    (Φ.pairing.root (Φ.highestRootIndex b))
    (Φ.fundamentalWeight b i)
    (Φ.highestRootCoefficient b i : ℝ)
    (Φ.rootLengthHalf i)
    (Φ.fundamentalWeight_ne_zero b i)
    ?_ (Φ.rootLengthHalf_pos i)
    (Φ.parabolicRootRep_fundamentalWeight_fixed b i)
    (Φ.parabolicRootRep_inner b i)
    (Φ.parabolicFixed_mem_span_fundamentalWeight b i)
    ?_ (Φ.inner_highestRoot_fundamentalWeight b i)
  · exact_mod_cast Φ.highestRootCoefficient_pos b i
  · intro g
    exact subset_convexHull ℝ Φ.rootSet
      (Φ.parabolicRootRep_root_mem_rootSet b i g (Φ.highestRootIndex b))

theorem EuclideanRootSystem.fundamentalWeight_gauge_le
    [Φ.pairing.IsIrreducible] (i : b.support) :
    gauge Φ.rootPolytope (Φ.fundamentalWeight b i) ≤
      Φ.rootLengthHalf i * ‖Φ.simpleRootDualBasis b i‖ ^ 2 /
        (Φ.highestRootCoefficient b i : ℝ) := by
  calc
    gauge Φ.rootPolytope (Φ.fundamentalWeight b i) ≤
        ‖Φ.fundamentalWeight b i‖ ^ 2 /
          ((Φ.highestRootCoefficient b i : ℝ) * Φ.rootLengthHalf i) :=
      Φ.fundamentalWeight_gauge_le_normSq_div b i
    _ = Φ.rootLengthHalf i * ‖Φ.simpleRootDualBasis b i‖ ^ 2 /
        (Φ.highestRootCoefficient b i : ℝ) := by
      have hd : 0 < Φ.rootLengthHalf i := Φ.rootLengthHalf_pos i
      have hm : (Φ.highestRootCoefficient b i : ℝ) ≠ 0 := by
        exact_mod_cast ne_of_gt (Φ.highestRootCoefficient_pos b i)
      rw [EuclideanRootSystem.fundamentalWeight, norm_smul,
        Real.norm_eq_abs, abs_of_pos hd]
      field_simp [ne_of_gt hd, hm]

omit [Nonempty ι] in
theorem EuclideanRootSystem.fundamentalWeight_gauge_le_loose
    [Φ.pairing.IsIrreducible] (i : b.support) :
    gauge Φ.rootPolytope (Φ.fundamentalWeight b i) ≤
      Φ.rootLengthHalf i * ‖Φ.simpleRootDualBasis b i‖ ^ 2 := by
  exact Φ.fundamentalWeight_gauge_le_simpleRootAverage b i

end RootPolytopeProjections
