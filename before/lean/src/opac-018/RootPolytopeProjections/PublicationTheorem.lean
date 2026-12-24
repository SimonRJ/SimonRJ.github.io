import RootPolytopeProjections.ArbitraryRootSubspace

/-!
# The publication endpoint for OPAC-018

The finite maximum of the explicit rootwise dilation witnesses controls the
orthogonal projection of the full ambient root polytope.
-/

namespace RootPolytopeProjections

open Set
open scoped InnerProductSpace Pointwise

variable {E : Type*}
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

theorem mem_smul_of_mem_smul_of_nonneg_le
    {P : Set E} (hconv : Convex ℝ P) (hzero : 0 ∈ P)
    {r R : ℝ} (hr : 0 ≤ r) (hR : 0 < R) (hrR : r ≤ R)
    {x : E} (hx : x ∈ r • P) : x ∈ R • P := by
  rcases hx with ⟨z, hz, hzEq⟩
  refine ⟨(r / R) • z, hconv.smul_mem_of_zero_mem hzero hz ⟨?_, ?_⟩, ?_⟩
  · exact div_nonneg hr hR.le
  · exact (div_le_one hR).2 hrR
  · change R • ((r / R) • z) = x
    change r • z = x at hzEq
    rw [smul_smul]
    convert hzEq using 1
    field_simp [hR.ne']

variable {ι : Type*}
  [Fintype ι]
  [Nonempty ι]
  [DecidableEq ι]
  [FiniteDimensional ℝ E]

variable (Φ : EuclideanRootSystem ι E)

theorem EuclideanRootSystem.publication_root_polytope_projection_lt_two
    (U : Submodule ℝ E) (hspan : Φ.IsRootSpanned U) [Nontrivial U] :
    ∃ κ : ℝ, 1 ≤ κ ∧ κ < 2 ∧
      U.orthogonalProjectionOnto '' Φ.rootPolytope ⊆
        κ • (Φ.rootSubsystem U hspan).rootPolytope := by
  classical
  let Ψ := Φ.rootSubsystem U hspan
  letI : Ψ.pairing.IsRootSystem := Ψ.isRootSystem
  letI : Ψ.pairing.IsCrystallographic := Ψ.isCrystallographic
  letI : Ψ.pairing.IsReduced := Ψ.isReduced
  letI : Fintype (Φ.subsystemIndex U) := Fintype.ofFinite _
  let rawScale : ι → ℝ := fun γ => Classical.choose
    (Φ.rootSubspace_projection_mem_smul_and_le_norm_sq_div U hspan γ)
  have hrawScale (γ : ι) : 0 ≤ rawScale γ ∧
      U.orthogonalProjectionOnto (Φ.pairing.root γ) ∈
        rawScale γ • Ψ.rootPolytope ∧
      rawScale γ ≤
        ‖U.orthogonalProjectionOnto (Φ.pairing.root γ)‖ ^ 2 /
          Φ.rootLengthHalf γ := by
    exact Classical.choose_spec
      (Φ.rootSubspace_projection_mem_smul_and_le_norm_sq_div U hspan γ)
  let scale : ι → ℝ := fun γ =>
    if Φ.pairing.root γ ∈ U then 1 else rawScale γ
  have hscale (γ : ι) : 0 ≤ scale γ ∧
      U.orthogonalProjectionOnto (Φ.pairing.root γ) ∈
        scale γ • Ψ.rootPolytope ∧ scale γ < 2 := by
    by_cases hγU : Φ.pairing.root γ ∈ U
    · let j : Φ.subsystemIndex U := ⟨γ, hγU⟩
      have hroot : Ψ.pairing.root j ∈ Ψ.rootPolytope :=
        subset_convexHull ℝ Ψ.rootSet (Ψ.root_mem_rootSet j)
      have hproj : U.orthogonalProjectionOnto (Φ.pairing.root γ) =
          Ψ.pairing.root j := by
        have hp := U.orthogonalProjectionOnto_mem_subspace_eq_self
          ⟨Φ.pairing.root γ, hγU⟩
        simpa [Ψ, j, EuclideanRootSystem.subsystemRoot] using hp
      have hscaleEq : scale γ = 1 := by simp [scale, hγU]
      rw [hscaleEq]
      refine ⟨zero_le_one, ?_, one_lt_two⟩
      simpa [hproj] using hroot
    · have hdata := hrawScale γ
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
      simpa [scale, hγU] using
        ⟨hdata.1, hdata.2.1, hdata.2.2.trans_lt hratio⟩
  obtain ⟨γmax, hγmax, hmax⟩ :=
    Finset.exists_max_image Finset.univ scale Finset.univ_nonempty
  let κ := scale γmax
  have hκlt : κ < 2 := (hscale γmax).2.2
  letI : Nonempty (Φ.subsystemIndex U) := Φ.subsystemIndex_nonempty U hspan
  let j : Φ.subsystemIndex U := Classical.choice inferInstance
  let bU : Ψ.pairing.Base := Classical.choice Ψ.pairing.nonempty_base
  letI : Nonempty bU.support := bU.toWeightBasis.index_nonempty
  have hzeroP : (0 : U) ∈ Ψ.rootPolytope := Ψ.zero_mem_rootPolytope bU
  have hjScale : scale (j : ι) = 1 := by
    simp [scale, j.property]
  have hκone : 1 ≤ κ := by
    rw [← hjScale]
    exact hmax (j : ι) (Finset.mem_univ _)
  have hrootProjection (γ : ι) :
      U.orthogonalProjectionOnto (Φ.pairing.root γ) ∈
        κ • Ψ.rootPolytope := by
    exact mem_smul_of_mem_smul_of_nonneg_le
      (convex_convexHull ℝ Ψ.rootSet) hzeroP
      (hscale γ).1 (lt_of_lt_of_le zero_lt_one hκone)
      (hmax γ (Finset.mem_univ _)) (hscale γ).2.1
  have hall : ∀ z ∈ Φ.rootPolytope,
      U.orthogonalProjectionOnto z ∈ κ • Ψ.rootPolytope := by
    intro z hz
    exact convexHull_min (𝕜 := ℝ)
      (t := {v : E | U.orthogonalProjectionOnto v ∈ κ • Ψ.rootPolytope})
      (by
        rintro _ ⟨γ, rfl⟩
        exact hrootProjection γ)
      (by
        exact ((convex_convexHull ℝ Ψ.rootSet).smul κ).linear_preimage
          U.orthogonalProjectionOnto.toLinearMap)
      hz
  refine ⟨κ, hκone, hκlt, ?_⟩
  rintro x ⟨z, hz, rfl⟩
  exact hall z hz

end RootPolytopeProjections
