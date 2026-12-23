import RootPolytopeProjections.DeletedWeylChamber
import RootPolytopeProjections.SimpleRootProjection

/-!
# Every root over a maximal parabolic subspace

The finite deleted Weyl group moves the projection of an arbitrary ambient
root to the antidominant chamber.  The chamber estimate then applies and is
transported back by projection and gauge equivariance.
-/

namespace RootPolytopeProjections

open Module Set
open scoped InnerProductSpace

variable {ι E : Type*}
  [Fintype ι]
  [Nonempty ι]
  [DecidableEq ι]
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable (Φ : EuclideanRootSystem ι E) (b : Φ.pairing.Base)

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] in
theorem EuclideanRootSystem.deletedProjectionOfRoot_weyl
    (α : b.support) (g : Φ.deletedWeylSubgroup b α) (γ : ι) :
    Φ.deletedProjectionOfRoot b α
        (Φ.pairing.weylGroupToPerm (g : Φ.pairing.weylGroup) γ) =
      Φ.deletedRootRep b α g (Φ.deletedProjectionOfRoot b α γ) := by
  apply ext_inner_right ℝ
  intro u
  let γ' := Φ.pairing.weylGroupToPerm (g : Φ.pairing.weylGroup) γ
  have hroot : Φ.pairing.root γ' =
      (g : Φ.pairing.weylGroup) • Φ.pairing.root γ := by
    exact (Φ.pairing.weylGroup_apply_root
      (g : Φ.pairing.weylGroup) γ).symm
  have hisoAmbient :
      ⟪(g : Φ.pairing.weylGroup) • Φ.pairing.root γ, (u : E)⟫_ℝ =
        ⟪Φ.pairing.root γ,
          ((g⁻¹ : Φ.deletedWeylSubgroup b α) : Φ.pairing.weylGroup) •
            (u : E)⟫_ℝ := by
    have h := Φ.weylGroupRootRep_inner (g : Φ.pairing.weylGroup)
      (Φ.pairing.root γ)
      (((g⁻¹ : Φ.deletedWeylSubgroup b α) : Φ.pairing.weylGroup) •
        (u : E))
    change ⟪(g : Φ.pairing.weylGroup) • Φ.pairing.root γ,
        (g : Φ.pairing.weylGroup) •
          (((g⁻¹ : Φ.deletedWeylSubgroup b α) : Φ.pairing.weylGroup) •
            (u : E))⟫_ℝ =
      ⟪Φ.pairing.root γ,
        ((g⁻¹ : Φ.deletedWeylSubgroup b α) : Φ.pairing.weylGroup) •
          (u : E)⟫_ℝ at h
    simpa using h
  have hisoDeleted :
      ⟪Φ.deletedProjectionOfRoot b α γ,
          Φ.deletedRootRep b α g⁻¹ u⟫_ℝ =
        ⟪Φ.deletedRootRep b α g
            (Φ.deletedProjectionOfRoot b α γ), u⟫_ℝ := by
    have h := Φ.deletedRootRep_inner b α g
      (Φ.deletedProjectionOfRoot b α γ)
      (Φ.deletedRootRep b α g⁻¹ u)
    simpa using h.symm
  calc
    ⟪Φ.deletedProjectionOfRoot b α γ', u⟫_ℝ =
        ⟪Φ.pairing.root γ', (u : E)⟫_ℝ :=
      (Φ.deletedSubspace b α).inner_orthogonalProjectionOnto_eq_of_mem_right
        u (Φ.pairing.root γ')
    _ = ⟪(g : Φ.pairing.weylGroup) • Φ.pairing.root γ, (u : E)⟫_ℝ := by
      rw [hroot]
    _ = ⟪Φ.pairing.root γ,
        ((g⁻¹ : Φ.deletedWeylSubgroup b α) : Φ.pairing.weylGroup) •
          (u : E)⟫_ℝ := hisoAmbient
    _ = ⟪Φ.pairing.root γ,
        (Φ.deletedRootRep b α g⁻¹ u : Φ.deletedSubspace b α)⟫_ℝ := by
      rfl
    _ = ⟪Φ.deletedProjectionOfRoot b α γ,
        Φ.deletedRootRep b α g⁻¹ u⟫_ℝ := by
      simp [EuclideanRootSystem.deletedProjectionOfRoot]
    _ = ⟪Φ.deletedRootRep b α g
        (Φ.deletedProjectionOfRoot b α γ), u⟫_ℝ := hisoDeleted

omit [Nonempty ι] in
theorem EuclideanRootSystem.maximalParabolic_root_projection_gauge_le_norm_sq_div
    (α : b.support) (γ : ι) [Nonempty (Φ.deletedIndex b α)] :
    gauge (Φ.deletedRootPolytope b α)
        (Φ.deletedProjectionOfRoot b α γ) ≤
      ‖Φ.deletedProjectionOfRoot b α γ‖ ^ 2 /
        Φ.rootLengthHalf γ := by
  obtain ⟨g, hanti⟩ := Φ.exists_deletedWeyl_antidominant b α
    (Φ.deletedProjectionOfRoot b α γ)
  let γ' := Φ.pairing.weylGroupToPerm (g : Φ.pairing.weylGroup) γ
  have hantiRoot (i : Φ.deletedIndex b α) :
      ⟪Φ.pairing.root γ', Φ.pairing.root (i : b.support)⟫_ℝ ≤ 0 := by
    calc
      ⟪Φ.pairing.root γ', Φ.pairing.root (i : b.support)⟫_ℝ =
          ⟪Φ.deletedProjectionOfRoot b α γ',
            Φ.deletedSimpleBasis b α i⟫_ℝ := by
        symm
        simpa only [EuclideanRootSystem.deletedProjectionOfRoot,
          Submodule.coe_inner, Φ.deletedSimpleBasis_coe_apply b α i] using
          (Φ.deletedSubspace b α).inner_orthogonalProjectionOnto_eq_of_mem_right
            (Φ.deletedSimpleBasis b α i) (Φ.pairing.root γ')
      _ = ⟪Φ.deletedRootRep b α g
          (Φ.deletedProjectionOfRoot b α γ),
            Φ.deletedSimpleBasis b α i⟫_ℝ := by
        rw [Φ.deletedProjectionOfRoot_weyl b α g γ]
      _ ≤ 0 := hanti i
  have hbound :=
    Φ.deletedRoot_projection_gauge_le_norm_sq_div_of_antidominant
      b α γ' hantiRoot
  have hprojSq :
      ‖Φ.deletedRootRep b α g (Φ.deletedProjectionOfRoot b α γ)‖ ^ 2 =
        ‖Φ.deletedProjectionOfRoot b α γ‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using
      Φ.deletedRootRep_inner b α g
        (Φ.deletedProjectionOfRoot b α γ)
        (Φ.deletedProjectionOfRoot b α γ)
  have hrootSq : ‖Φ.pairing.root γ'‖ ^ 2 =
      ‖Φ.pairing.root γ‖ ^ 2 := by
    have h := Φ.weylGroupRootRep_inner (g : Φ.pairing.weylGroup)
      (Φ.pairing.root γ) (Φ.pairing.root γ)
    change ⟪(g : Φ.pairing.weylGroup) • Φ.pairing.root γ,
        (g : Φ.pairing.weylGroup) • Φ.pairing.root γ⟫_ℝ =
      ⟪Φ.pairing.root γ, Φ.pairing.root γ⟫_ℝ at h
    rw [Φ.pairing.weylGroup_apply_root] at h
    simpa only [real_inner_self_eq_norm_sq] using h
  have hlength : Φ.rootLengthHalf γ' = Φ.rootLengthHalf γ := by
    unfold EuclideanRootSystem.rootLengthHalf
    rw [hrootSq]
  rw [Φ.deletedProjectionOfRoot_weyl b α g γ,
    Φ.gauge_deletedRootPolytope_deletedRootRep b α g,
    hprojSq, hlength] at hbound
  exact hbound

omit [Nonempty ι] in
theorem EuclideanRootSystem.maximalParabolic_root_projection_gauge_lt_two
    (α : b.support) (γ : ι) [Nonempty (Φ.deletedIndex b α)]
    (hγU : Φ.pairing.root γ ∉ Φ.deletedSubspace b α) :
    gauge (Φ.deletedRootPolytope b α)
      (Φ.deletedProjectionOfRoot b α γ) < 2 := by
  obtain ⟨g, hanti⟩ := Φ.exists_deletedWeyl_antidominant b α
    (Φ.deletedProjectionOfRoot b α γ)
  let γ' := Φ.pairing.weylGroupToPerm (g : Φ.pairing.weylGroup) γ
  have hroot : Φ.pairing.root γ' =
      (g : Φ.pairing.weylGroup) • Φ.pairing.root γ := by
    exact (Φ.pairing.weylGroup_apply_root
      (g : Φ.pairing.weylGroup) γ).symm
  have hγ'U : Φ.pairing.root γ' ∉ Φ.deletedSubspace b α := by
    intro hmem
    have hback := Φ.deletedWeyl_smul_mem b α g⁻¹ hmem
    rw [hroot] at hback
    apply hγU
    simpa using hback
  have hantiRoot (i : Φ.deletedIndex b α) :
      ⟪Φ.pairing.root γ', Φ.pairing.root (i : b.support)⟫_ℝ ≤ 0 := by
    calc
      ⟪Φ.pairing.root γ', Φ.pairing.root (i : b.support)⟫_ℝ =
          ⟪Φ.deletedProjectionOfRoot b α γ',
            Φ.deletedSimpleBasis b α i⟫_ℝ := by
        symm
        simpa only [EuclideanRootSystem.deletedProjectionOfRoot,
          Submodule.coe_inner, Φ.deletedSimpleBasis_coe_apply b α i] using
          (Φ.deletedSubspace b α).inner_orthogonalProjectionOnto_eq_of_mem_right
            (Φ.deletedSimpleBasis b α i) (Φ.pairing.root γ')
      _ = ⟪Φ.deletedRootRep b α g
          (Φ.deletedProjectionOfRoot b α γ),
            Φ.deletedSimpleBasis b α i⟫_ℝ := by
        rw [Φ.deletedProjectionOfRoot_weyl b α g γ]
      _ ≤ 0 := hanti i
  have hbound := Φ.deletedRoot_projection_gauge_lt_two_of_antidominant
    b α γ' hγ'U hantiRoot
  rw [Φ.deletedProjectionOfRoot_weyl b α g γ,
    Φ.gauge_deletedRootPolytope_deletedRootRep b α g] at hbound
  exact hbound

end RootPolytopeProjections
