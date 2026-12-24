import RootPolytopeProjections.AntidominantGauge
import RootPolytopeProjections.ProjectionStrict
import RootPolytopeProjections.RootSubsystem

/-!
# Projection of an ambient root to an arbitrary root-spanned subspace

The subsystem Weyl group moves the literal orthogonal projection to an
antidominant chamber.  Ambient crystallographic pairings then supply the
integer coefficients consumed by the quantitative gauge theorem.
-/

namespace RootPolytopeProjections

open Module Set
open scoped InnerProductSpace Pointwise

variable {ι E : Type*}
  [Fintype ι]
  [Nonempty ι]
  [DecidableEq ι]
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable (Φ : EuclideanRootSystem ι E)

omit [Nonempty ι] in
theorem EuclideanRootSystem.rootSubspace_projection_mem_smul_and_le_norm_sq_div
    (U : Submodule ℝ E) (hspan : Φ.IsRootSpanned U) [Nontrivial U]
    (γ : ι) :
    ∃ r : ℝ, 0 ≤ r ∧
      U.orthogonalProjectionOnto (Φ.pairing.root γ) ∈
        r • (Φ.rootSubsystem U hspan).rootPolytope ∧
      r ≤ ‖U.orthogonalProjectionOnto (Φ.pairing.root γ)‖ ^ 2 /
        Φ.rootLengthHalf γ := by
  classical
  let Ψ := Φ.rootSubsystem U hspan
  letI : Ψ.pairing.IsRootSystem := Ψ.isRootSystem
  letI : Ψ.pairing.IsCrystallographic := Ψ.isCrystallographic
  letI : Ψ.pairing.IsReduced := Ψ.isReduced
  letI : Fintype (Φ.subsystemIndex U) := Fintype.ofFinite _
  let bU : Ψ.pairing.Base := Classical.choice Ψ.pairing.nonempty_base
  letI : Nonempty bU.support := bU.toWeightBasis.index_nonempty
  letI : Nonempty (Φ.subsystemIndex U) :=
    ⟨((Classical.choice (inferInstance : Nonempty bU.support) : bU.support) :
      Φ.subsystemIndex U)⟩
  let p : U := U.orthogonalProjectionOnto (Φ.pairing.root γ)
  obtain ⟨g, hanti⟩ := Ψ.exists_weyl_antidominant bU p
  let y : U := Ψ.pairing.weylGroupRootRep g p
  let k : bU.support → Φ.subsystemIndex U := fun i =>
    Ψ.pairing.weylGroupToPerm g⁻¹ (i : Φ.subsystemIndex U)
  let dγ : ℝ := Φ.rootLengthHalf γ
  let s : bU.support → ℝ := fun i =>
    -Φ.pairing.pairing (k i : ι) γ
  have hdγ : 0 < dγ := Φ.rootLengthHalf_pos γ
  have htransport (i : bU.support) :
      ⟪y, Ψ.pairing.root i⟫_ℝ = ⟪p, Ψ.pairing.root (k i)⟫_ℝ := by
    have h := Ψ.weylGroupRootRep_inner g p
      (Ψ.pairing.weylGroupRootRep g⁻¹ (Ψ.pairing.root i))
    change ⟪g • p, g • (g⁻¹ • Ψ.pairing.root i)⟫_ℝ =
      ⟪p, g⁻¹ • Ψ.pairing.root i⟫_ℝ at h
    simp only [smul_smul, mul_inv_cancel, one_smul] at h
    rw [Ψ.pairing.weylGroup_apply_root] at h
    exact h
  have hprojection (i : bU.support) :
      ⟪p, Ψ.pairing.root (k i)⟫_ℝ =
        ⟪Φ.pairing.root γ, Φ.pairing.root (k i : ι)⟫_ℝ := by
    change ⟪U.orthogonalProjectionOnto (Φ.pairing.root γ),
        Φ.subsystemRoot U (k i)⟫_ℝ =
      ⟪Φ.pairing.root γ, Φ.pairing.root (k i : ι)⟫_ℝ
    simp [EuclideanRootSystem.subsystemRoot]
  have hambient (i : bU.support) :
      ⟪Φ.pairing.root γ, Φ.pairing.root (k i : ι)⟫_ℝ =
        dγ * Φ.pairing.pairing (k i : ι) γ := by
    have hroot := Φ.innerInvariantForm.two_mul_apply_root_root (k i : ι) γ
    rw [Φ.innerInvariantForm_apply, Φ.innerInvariantForm_apply,
      real_inner_self_eq_norm_sq] at hroot
    rw [real_inner_comm]
    unfold dγ EuclideanRootSystem.rootLengthHalf
    nlinarith
  have hcoeff (i : bU.support) :
      ⟪y, Ψ.pairing.root i⟫_ℝ = -(dγ * s i) := by
    rw [htransport i, hprojection i, hambient i]
    simp [s]
  have hs (i : bU.support) : s i = 0 ∨ 1 ≤ s i := by
    letI : Φ.pairing.IsCrystallographic := Φ.isCrystallographic
    have hsnonneg : 0 ≤ s i := by
      have hi := hanti i
      rw [hcoeff i] at hi
      nlinarith
    have hint : Φ.pairing.pairingIn ℤ (k i : ι) γ ≤ 0 := by
      change 0 ≤ -Φ.pairing.pairing (k i : ι) γ at hsnonneg
      rw [← Φ.pairing.algebraMap_pairingIn ℤ] at hsnonneg
      change 0 ≤ -(Φ.pairing.pairingIn ℤ (k i : ι) γ : ℝ) at hsnonneg
      exact_mod_cast (show
        (Φ.pairing.pairingIn ℤ (k i : ι) γ : ℝ) ≤ 0 by linarith)
    by_cases hzero : Φ.pairing.pairingIn ℤ (k i : ι) γ = 0
    · left
      change -Φ.pairing.pairing (k i : ι) γ = 0
      rw [← Φ.pairing.algebraMap_pairingIn ℤ, hzero, map_zero, neg_zero]
    · right
      have hone : 1 ≤ -Φ.pairing.pairingIn ℤ (k i : ι) γ := by omega
      change 1 ≤ -Φ.pairing.pairing (k i : ι) γ
      rw [← Φ.pairing.algebraMap_pairingIn ℤ]
      change 1 ≤ -(Φ.pairing.pairingIn ℤ (k i : ι) γ : ℝ)
      exact_mod_cast hone
  obtain ⟨r, hrnonneg, hymem, hrle⟩ :=
    Ψ.antidominant_mem_smul_and_le_norm_sq_div bU y dγ s
      hdγ hs hcoeff
  have hnorm : ‖y‖ ^ 2 = ‖p‖ ^ 2 := by
    simpa only [y, real_inner_self_eq_norm_sq] using
      Ψ.weylGroupRootRep_inner g p p
  have hpmem : p ∈ r • Ψ.rootPolytope := by
    rcases hymem with ⟨z, hz, hzEq⟩
    refine ⟨Ψ.pairing.weylGroupRootRep g⁻¹ z,
      Ψ.weylGroupRootRep_mem_rootPolytope g⁻¹ hz, ?_⟩
    have hmap := congrArg
      (fun v : U => Ψ.pairing.weylGroupRootRep g⁻¹ v) hzEq
    simpa [y] using hmap
  refine ⟨r, hrnonneg, ?_, ?_⟩
  · simpa [Ψ, p] using hpmem
  · change r ≤ ‖p‖ ^ 2 / dγ
    rw [← hnorm]
    exact hrle

omit [Nonempty ι] in
theorem EuclideanRootSystem.rootSubspace_projection_gauge_le_norm_sq_div
    (U : Submodule ℝ E) (hspan : Φ.IsRootSpanned U) [Nontrivial U]
    (γ : ι) :
    gauge (Φ.rootSubsystem U hspan).rootPolytope
        (U.orthogonalProjectionOnto (Φ.pairing.root γ)) ≤
      ‖U.orthogonalProjectionOnto (Φ.pairing.root γ)‖ ^ 2 /
        Φ.rootLengthHalf γ := by
  obtain ⟨r, hr, hmem, hrle⟩ :=
    Φ.rootSubspace_projection_mem_smul_and_le_norm_sq_div U hspan γ
  exact (gauge_le_of_mem hr hmem).trans hrle

omit [Nonempty ι] in
theorem EuclideanRootSystem.rootSubspace_projection_gauge_lt_two
    (U : Submodule ℝ E) (hspan : Φ.IsRootSpanned U) [Nontrivial U]
    (γ : ι) (hγU : Φ.pairing.root γ ∉ U) :
    gauge (Φ.rootSubsystem U hspan).rootPolytope
        (U.orthogonalProjectionOnto (Φ.pairing.root γ)) < 2 := by
  have hbound := Φ.rootSubspace_projection_gauge_le_norm_sq_div U hspan γ
  have hstrict :
      ‖U.orthogonalProjectionOnto (Φ.pairing.root γ)‖ ^ 2 <
        ‖Φ.pairing.root γ‖ ^ 2 := by
    have hs := sq_norm_starProjection_lt_of_not_mem U hγU
    change ‖(U.orthogonalProjectionOnto (Φ.pairing.root γ) : E)‖ ^ 2 <
      ‖Φ.pairing.root γ‖ ^ 2 at hs
    exact hs
  have hd : 0 < Φ.rootLengthHalf γ := Φ.rootLengthHalf_pos γ
  have hratio :
      ‖U.orthogonalProjectionOnto (Φ.pairing.root γ)‖ ^ 2 /
          Φ.rootLengthHalf γ < 2 := by
    apply (div_lt_iff₀ hd).2
    unfold EuclideanRootSystem.rootLengthHalf
    nlinarith
  exact hbound.trans_lt hratio

end RootPolytopeProjections
