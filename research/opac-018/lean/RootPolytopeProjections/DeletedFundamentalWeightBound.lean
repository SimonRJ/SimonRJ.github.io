import RootPolytopeProjections.DeletedParabolicAction

/-!
# Fundamental-weight bounds in the deleted simple-root subspace

This is the maximal-parabolic version of the simple-root orbit average.  The
ambient root pairing is restricted only through its proved invariant subspace;
no subsystem result is inserted as a premise.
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
theorem EuclideanRootSystem.deletedFundamentalWeight_ne_zero
    (α : b.support) (i : Φ.deletedIndex b α) :
    Φ.deletedFundamentalWeight b α i ≠ 0 := by
  rw [EuclideanRootSystem.deletedFundamentalWeight]
  exact smul_ne_zero (ne_of_gt (Φ.rootLengthHalf_pos (i : b.support)))
    ((Φ.deletedSimpleDualBasis b α).ne_zero i)

omit [Nonempty ι] in
theorem EuclideanRootSystem.deletedFundamentalWeight_gauge_le
    (α : b.support) (i : Φ.deletedIndex b α) :
    gauge (Φ.deletedRootPolytope b α) (Φ.deletedFundamentalWeight b α i) ≤
      Φ.rootLengthHalf (i : b.support) *
        ‖Φ.deletedSimpleDualBasis b α i‖ ^ 2 := by
  letI : Φ.pairing.IsRootSystem := Φ.isRootSystem
  letI : Φ.pairing.IsCrystallographic := Φ.isCrystallographic
  letI : Φ.pairing.IsReduced := Φ.isReduced
  letI : Finite Φ.pairing.weylGroup :=
    Finite.of_injective Φ.pairing.weylGroupToPerm
      (Φ.weylGroupToPerm_injective b)
  letI : Fintype (Φ.deletedParabolicWeylSubgroup b α i) := Fintype.ofFinite _
  have hinner :
      ⟪Φ.deletedSimpleBasis b α i, Φ.deletedFundamentalWeight b α i⟫_ℝ =
        1 * Φ.rootLengthHalf (i : b.support) := by
    rw [real_inner_comm,
      Φ.inner_deletedFundamentalWeight_deletedSimple b α i i]
    simp
  calc
    gauge (Φ.deletedRootPolytope b α) (Φ.deletedFundamentalWeight b α i) ≤
        ‖Φ.deletedFundamentalWeight b α i‖ ^ 2 /
          (1 * Φ.rootLengthHalf (i : b.support)) := by
      refine gauge_le_normSq_div_of_orbit_average_data
        (Φ.deletedRootPolytope b α)
        (convex_convexHull ℝ (Φ.deletedRootSet b α))
        (Φ.deletedParabolicRootRep b α i)
        (Φ.deletedSimpleBasis b α i)
        (Φ.deletedFundamentalWeight b α i)
        1 (Φ.rootLengthHalf (i : b.support))
        (Φ.deletedFundamentalWeight_ne_zero b α i)
        one_pos (Φ.rootLengthHalf_pos (i : b.support))
        (Φ.deletedParabolicRootRep_fundamentalWeight_fixed b α i)
        (Φ.deletedParabolicRootRep_inner b α i)
        (Φ.deletedParabolicFixed_mem_span_fundamentalWeight b α i)
        ?_ hinner
      intro g
      exact subset_convexHull ℝ (Φ.deletedRootSet b α)
        (Φ.deletedParabolicRootRep_simpleRoot_mem b α i g i)
    _ = Φ.rootLengthHalf (i : b.support) *
        ‖Φ.deletedSimpleDualBasis b α i‖ ^ 2 := by
      have hd : 0 < Φ.rootLengthHalf (i : b.support) :=
        Φ.rootLengthHalf_pos (i : b.support)
      rw [EuclideanRootSystem.deletedFundamentalWeight, norm_smul,
        Real.norm_eq_abs, abs_of_pos hd]
      field_simp [ne_of_gt hd]

omit [Nonempty ι] in
theorem EuclideanRootSystem.deletedFundamentalWeight_mem_smul_rootPolytope
    (α : b.support) (i : Φ.deletedIndex b α) :
    Φ.deletedFundamentalWeight b α i ∈
      (Φ.rootLengthHalf (i : b.support) *
        ‖Φ.deletedSimpleDualBasis b α i‖ ^ 2) •
          Φ.deletedRootPolytope b α := by
  letI : Φ.pairing.IsRootSystem := Φ.isRootSystem
  letI : Φ.pairing.IsCrystallographic := Φ.isCrystallographic
  letI : Φ.pairing.IsReduced := Φ.isReduced
  letI : Finite Φ.pairing.weylGroup :=
    Finite.of_injective Φ.pairing.weylGroupToPerm
      (Φ.weylGroupToPerm_injective b)
  letI : Fintype (Φ.deletedParabolicWeylSubgroup b α i) := Fintype.ofFinite _
  have hinner :
      ⟪Φ.deletedSimpleBasis b α i, Φ.deletedFundamentalWeight b α i⟫_ℝ =
        1 * Φ.rootLengthHalf (i : b.support) := by
    rw [real_inner_comm,
      Φ.inner_deletedFundamentalWeight_deletedSimple b α i i]
    simp
  have hmem := mem_inv_smul_of_orbit_average_data
    (Φ.deletedRootPolytope b α)
    (convex_convexHull ℝ (Φ.deletedRootSet b α))
    (Φ.deletedParabolicRootRep b α i)
    (Φ.deletedSimpleBasis b α i)
    (Φ.deletedFundamentalWeight b α i)
    1 (Φ.rootLengthHalf (i : b.support))
    (Φ.deletedFundamentalWeight_ne_zero b α i)
    one_pos (Φ.rootLengthHalf_pos (i : b.support))
    (Φ.deletedParabolicRootRep_fundamentalWeight_fixed b α i)
    (Φ.deletedParabolicRootRep_inner b α i)
    (Φ.deletedParabolicFixed_mem_span_fundamentalWeight b α i)
    (fun g => subset_convexHull ℝ (Φ.deletedRootSet b α)
      (Φ.deletedParabolicRootRep_simpleRoot_mem b α i g i))
    hinner
  have hd : 0 < Φ.rootLengthHalf (i : b.support) :=
    Φ.rootLengthHalf_pos (i : b.support)
  have hcoef :
      (1 * Φ.rootLengthHalf (i : b.support) /
        ‖Φ.deletedFundamentalWeight b α i‖ ^ 2)⁻¹ =
      Φ.rootLengthHalf (i : b.support) *
        ‖Φ.deletedSimpleDualBasis b α i‖ ^ 2 := by
    rw [EuclideanRootSystem.deletedFundamentalWeight, norm_smul,
      Real.norm_eq_abs, abs_of_pos hd]
    field_simp [ne_of_gt hd,
      (Φ.deletedSimpleDualBasis b α).ne_zero i]
  rw [← hcoef]
  exact hmem

end RootPolytopeProjections
