import RootPolytopeProjections.DeletedFundamentalWeightBound
import RootPolytopeProjections.DeletedRootAssembly
import RootPolytopeProjections.DualBasisNonnegative

/-!
# The deleted simple-root projection

This file binds the exact reverse Cartan couplings and projection coefficients
for the maximal-parabolic subspace.
-/

namespace RootPolytopeProjections

open Module Set
open scoped BigOperators InnerProductSpace Pointwise

variable {ι E : Type*}
  [Fintype ι]
  [Nonempty ι]
  [DecidableEq ι]
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable (Φ : EuclideanRootSystem ι E) (b : Φ.pairing.Base)

noncomputable def EuclideanRootSystem.deletedReverseCoupling
    (α : b.support) (i : Φ.deletedIndex b α) : ℝ :=
  -Φ.pairing.pairing (i : b.support) α

omit [Nonempty ι] [DecidableEq ι] [FiniteDimensional ℝ E] in
theorem EuclideanRootSystem.deletedReverseCoupling_zero_or_one_le
    (α : b.support) (i : Φ.deletedIndex b α) :
    Φ.deletedReverseCoupling b α i = 0 ∨
      1 ≤ Φ.deletedReverseCoupling b α i := by
  letI : Φ.pairing.IsCrystallographic := Φ.isCrystallographic
  have hine : ((i : b.support) : ι) ≠ (α : ι) := by
    intro h
    exact i.property (Subtype.ext h)
  have hle : Φ.pairing.pairingIn ℤ (i : b.support) α ≤ 0 :=
    b.pairingIn_le_zero_of_ne hine (i : b.support).property α.property
  by_cases hzero : Φ.pairing.pairingIn ℤ (i : b.support) α = 0
  · left
    rw [EuclideanRootSystem.deletedReverseCoupling,
      ← Φ.pairing.algebraMap_pairingIn ℤ, hzero, map_zero, neg_zero]
  · right
    have hone : 1 ≤ -Φ.pairing.pairingIn ℤ (i : b.support) α := by
      omega
    rw [EuclideanRootSystem.deletedReverseCoupling,
      ← Φ.pairing.algebraMap_pairingIn ℤ]
    change 1 ≤ -(Φ.pairing.pairingIn ℤ (i : b.support) α : ℝ)
    exact_mod_cast hone

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] [FiniteDimensional ℝ E] in
theorem EuclideanRootSystem.inner_deletedSimple_eq_neg_length_coupling
    (α : b.support) (i : Φ.deletedIndex b α) :
    ⟪Φ.pairing.root α, Φ.pairing.root (i : b.support)⟫_ℝ =
      -(Φ.rootLengthHalf α * Φ.deletedReverseCoupling b α i) := by
  have hroot := Φ.innerInvariantForm.two_mul_apply_root_root (i : b.support) α
  rw [Φ.innerInvariantForm_apply, Φ.innerInvariantForm_apply,
    real_inner_self_eq_norm_sq] at hroot
  rw [real_inner_comm]
  unfold EuclideanRootSystem.rootLengthHalf
    EuclideanRootSystem.deletedReverseCoupling
  nlinarith

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] [FiniteDimensional ℝ E] in
theorem EuclideanRootSystem.deletedSimpleRoot_not_mem_deletedSubspace
    (α : b.support) :
    Φ.pairing.root α ∉ Φ.deletedSubspace b α := by
  letI : Φ.pairing.IsRootSystem := Φ.isRootSystem
  have hnot := b.toWeightBasis.linearIndependent.notMem_span_image
    (s := {i : b.support | i ≠ α}) (x := α) (by simp)
  have hrange :
      Set.range (fun i : Φ.deletedIndex b α =>
        Φ.pairing.root (i : b.support)) =
      b.toWeightBasis '' {i : b.support | i ≠ α} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨(i : b.support), i.property, by simp⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, by simp⟩
  rw [EuclideanRootSystem.deletedSubspace, hrange]
  simpa using hnot

omit [Nonempty ι] [DecidableEq ι] [FiniteDimensional ℝ E] in
theorem EuclideanRootSystem.inner_deletedSimpleBasis_nonpos_of_ne
    (α : b.support) (i j : Φ.deletedIndex b α) (hij : i ≠ j) :
    ⟪Φ.deletedSimpleBasis b α i, Φ.deletedSimpleBasis b α j⟫_ℝ ≤ 0 := by
  have hcoe : (i : b.support) ≠ (j : b.support) := by
    intro h
    exact hij (Subtype.ext h)
  simpa only [Submodule.coe_inner,
    Φ.deletedSimpleBasis_coe_apply b α] using
      Φ.simpleRoot_inner_nonpos_of_ne b
        (i : b.support) (j : b.support) hcoe

omit [Nonempty ι] in
theorem EuclideanRootSystem.inner_deletedSimpleDualBasis_nonneg
    (α : b.support) (i j : Φ.deletedIndex b α) :
    0 ≤ ⟪Φ.deletedSimpleDualBasis b α i,
      Φ.deletedSimpleDualBasis b α j⟫_ℝ := by
  simpa only [EuclideanRootSystem.deletedSimpleDualBasis] using
    inner_dualBasis_nonneg_of_pairwise_inner_nonpos
      (Φ.deletedSimpleBasis b α)
      (Φ.inner_deletedSimpleBasis_nonpos_of_ne b α) i j

noncomputable def EuclideanRootSystem.deletedProjection
    (α : b.support) : Φ.deletedSubspace b α :=
  (Φ.deletedSubspace b α).orthogonalProjectionOnto (Φ.pairing.root α)

omit [Nonempty ι] in
theorem EuclideanRootSystem.deletedProjection_eq_neg_sum_coupling_dual
    (α : b.support) :
    Φ.deletedProjection b α =
      ∑ i : Φ.deletedIndex b α,
        -(Φ.rootLengthHalf α * Φ.deletedReverseCoupling b α i) •
          Φ.deletedSimpleDualBasis b α i := by
  have hdual (i j : Φ.deletedIndex b α) :
      ⟪Φ.deletedSimpleDualBasis b α i, Φ.deletedSimpleBasis b α j⟫_ℝ =
        if i = j then 1 else 0 := by
    simpa [eq_comm] using Φ.inner_deletedDual_deletedSimple b α i j
  have hexpansion := sum_inner_smul_of_inner_dual_basis
    (Φ.deletedSimpleBasis b α)
    (fun i => Φ.deletedSimpleDualBasis b α i) hdual
    (Φ.deletedProjection b α)
  rw [← hexpansion]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  calc
    ⟪Φ.deletedProjection b α, Φ.deletedSimpleBasis b α i⟫_ℝ =
        ⟪Φ.pairing.root α,
          (Φ.deletedSimpleBasis b α i : Φ.deletedSubspace b α)⟫_ℝ := by
      exact (Φ.deletedSubspace b α).inner_orthogonalProjectionOnto_eq_of_mem_right
        (Φ.deletedSimpleBasis b α i) (Φ.pairing.root α)
    _ = ⟪Φ.pairing.root α, Φ.pairing.root (i : b.support)⟫_ℝ := by
      rw [Φ.deletedSimpleBasis_coe_apply b α i]
    _ = -(Φ.rootLengthHalf α * Φ.deletedReverseCoupling b α i) :=
      Φ.inner_deletedSimple_eq_neg_length_coupling b α i

omit [Nonempty ι] in
theorem EuclideanRootSystem.deletedProjection_gauge_le
    (α : b.support) [Nonempty (Φ.deletedIndex b α)] :
    gauge (Φ.deletedRootPolytope b α) (-Φ.deletedProjection b α) ≤
      Φ.rootLengthHalf α *
        ∑ i : Φ.deletedIndex b α,
          Φ.deletedReverseCoupling b α i *
            ‖Φ.deletedSimpleDualBasis b α i‖ ^ 2 := by
  let dα := Φ.rootLengthHalf α
  let s : Φ.deletedIndex b α → ℝ := fun i => Φ.deletedReverseCoupling b α i
  let h : Φ.deletedIndex b α → ℝ := fun i =>
    ‖Φ.deletedSimpleDualBasis b α i‖ ^ 2
  let x : Φ.deletedIndex b α → Φ.deletedSubspace b α := fun i =>
    (dα * s i) • Φ.deletedSimpleDualBasis b α i
  let r : Φ.deletedIndex b α → ℝ := fun i => dα * s i * h i
  have hdα : 0 < dα := Φ.rootLengthHalf_pos α
  have hs (i : Φ.deletedIndex b α) : 0 ≤ s i := by
    rcases Φ.deletedReverseCoupling_zero_or_one_le b α i with hzero | hone
    · simp [s, hzero]
    · exact hone.trans' zero_le_one
  have hr (i : Φ.deletedIndex b α) : 0 ≤ r i := by
    exact mul_nonneg (mul_nonneg hdα.le (hs i)) (sq_nonneg _)
  have hx (i : Φ.deletedIndex b α) :
      x i ∈ r i • Φ.deletedRootPolytope b α := by
    let di := Φ.rootLengthHalf (i : b.support)
    let hi := ‖Φ.deletedSimpleDualBasis b α i‖ ^ 2
    let qi := dα * s i / di
    have hdi : 0 < di := Φ.rootLengthHalf_pos (i : b.support)
    have hω := Φ.deletedFundamentalWeight_mem_smul_rootPolytope b α i
    rcases hω with ⟨z, hz, hzω⟩
    refine ⟨z, hz, ?_⟩
    have hscaled := congrArg (fun v : Φ.deletedSubspace b α => qi • v) hzω
    have hqdi : qi * di = dα * s i := by
      dsimp [qi]
      field_simp [hdi.ne']
    rw [EuclideanRootSystem.deletedFundamentalWeight,
      smul_smul, smul_smul, ← mul_assoc, hqdi] at hscaled
    change r i • z = x i
    simpa [r, x, h, hi, s, di, mul_assoc] using hscaled
  have hsumMem := finset_sum_mem_sum_smul_of_mem_smul
    (Φ.deletedRootPolytope b α)
    (convex_convexHull ℝ (Φ.deletedRootSet b α))
    (Φ.zero_mem_deletedRootPolytope b α)
    Finset.univ r x
    (fun i hi => hr i) (fun i hi => hx i)
  have hnegProjection :
      -Φ.deletedProjection b α = ∑ i : Φ.deletedIndex b α, x i := by
    rw [Φ.deletedProjection_eq_neg_sum_coupling_dual b α]
    simp [x, dα, s]
  have hsumR : (∑ i : Φ.deletedIndex b α, r i) =
      dα * ∑ i : Φ.deletedIndex b α, s i * h i := by
    simp [r, Finset.mul_sum, mul_assoc]
  apply gauge_le_of_mem
    (mul_nonneg hdα.le (Finset.sum_nonneg fun i hi =>
      mul_nonneg (hs i) (sq_nonneg _)))
  rw [hnegProjection, ← hsumR]
  exact hsumMem

omit [Nonempty ι] in
theorem EuclideanRootSystem.simpleRoot_neg_projection_gauge_lt_two
    (α : b.support) [Nonempty (Φ.deletedIndex b α)] :
    gauge (Φ.deletedRootPolytope b α) (-Φ.deletedProjection b α) < 2 := by
  let s : Φ.deletedIndex b α → ℝ := fun i =>
    Φ.deletedReverseCoupling b α i
  have hsnonneg (i : Φ.deletedIndex b α) : 0 ≤ s i := by
    rcases Φ.deletedReverseCoupling_zero_or_one_le b α i with hzero | hone
    · simp [s, hzero]
    · exact hone.trans' zero_le_one
  apply deletedRoot_factorTwo_of_dualBasis_and_gauge_bound
    (Φ.deletedSubspace b α)
    (Φ.deletedSimpleBasis b α)
    (fun i => Φ.deletedSimpleDualBasis b α i)
    (Φ.pairing.root α)
    (Φ.rootLengthHalf α)
    (gauge (Φ.deletedRootPolytope b α) (-Φ.deletedProjection b α))
    s
  · intro i j
    simpa [eq_comm] using Φ.inner_deletedDual_deletedSimple b α i j
  · intro i
    simpa only [Φ.deletedSimpleBasis_coe_apply b α] using
      Φ.inner_deletedSimple_eq_neg_length_coupling b α i
  · intro i j hij
    exact mul_nonneg
      (mul_nonneg (hsnonneg i) (hsnonneg j))
      (Φ.inner_deletedSimpleDualBasis_nonneg b α i j)
  · exact Φ.deletedSimpleRoot_not_mem_deletedSubspace b α
  · exact Φ.rootLengthHalf_pos α
  · intro i
    exact Φ.deletedReverseCoupling_zero_or_one_le b α i
  · unfold EuclideanRootSystem.rootLengthHalf
    ring
  · exact Φ.deletedProjection_gauge_le b α

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] [FiniteDimensional ℝ E] in
theorem EuclideanRootSystem.deletedRootPolytope_neg_mem
    (α : b.support) {x : Φ.deletedSubspace b α}
    (hx : x ∈ Φ.deletedRootPolytope b α) :
    -x ∈ Φ.deletedRootPolytope b α := by
  have hroots : -(Φ.deletedRootSet b α) = Φ.deletedRootSet b α := by
    ext y
    constructor
    · intro hy
      have hny : -y ∈ Φ.deletedRootSet b α := Set.mem_neg.mp hy
      simpa using Φ.neg_mem_deletedRootSet b α hny
    · intro hy
      exact Set.mem_neg.mpr (Φ.neg_mem_deletedRootSet b α hy)
  have hpoly : -(Φ.deletedRootPolytope b α) =
      Φ.deletedRootPolytope b α := by
    calc
      -(Φ.deletedRootPolytope b α) =
          convexHull ℝ (-Φ.deletedRootSet b α) := by
        rw [EuclideanRootSystem.deletedRootPolytope, convexHull_neg]
      _ = Φ.deletedRootPolytope b α := by
        rw [hroots, EuclideanRootSystem.deletedRootPolytope]
  have hneg : -x ∈ -(Φ.deletedRootPolytope b α) := Set.neg_mem_neg.mpr hx
  rwa [hpoly] at hneg

omit [Nonempty ι] in
theorem EuclideanRootSystem.simpleRoot_projection_gauge_lt_two
    (α : b.support) [Nonempty (Φ.deletedIndex b α)] :
    gauge (Φ.deletedRootPolytope b α) (Φ.deletedProjection b α) < 2 := by
  rw [← gauge_neg (fun x hx => Φ.deletedRootPolytope_neg_mem b α hx)
    (Φ.deletedProjection b α)]
  exact Φ.simpleRoot_neg_projection_gauge_lt_two b α

/-! ## An arbitrary ambient root in the deleted-subsystem antidominant chamber -/

noncomputable def EuclideanRootSystem.deletedRootReverseCoupling
    (α : b.support) (γ : ι) (i : Φ.deletedIndex b α) : ℝ :=
  -Φ.pairing.pairing (i : b.support) γ

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] [FiniteDimensional ℝ E] in
theorem EuclideanRootSystem.inner_root_deletedSimple_eq_neg_length_coupling
    (α : b.support) (γ : ι) (i : Φ.deletedIndex b α) :
    ⟪Φ.pairing.root γ, Φ.pairing.root (i : b.support)⟫_ℝ =
      -(Φ.rootLengthHalf γ * Φ.deletedRootReverseCoupling b α γ i) := by
  have hroot := Φ.innerInvariantForm.two_mul_apply_root_root (i : b.support) γ
  rw [Φ.innerInvariantForm_apply, Φ.innerInvariantForm_apply,
    real_inner_self_eq_norm_sq] at hroot
  rw [real_inner_comm]
  unfold EuclideanRootSystem.rootLengthHalf
    EuclideanRootSystem.deletedRootReverseCoupling
  nlinarith

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] [FiniteDimensional ℝ E] in
theorem EuclideanRootSystem.deletedRootReverseCoupling_zero_or_one_le_of_inner_nonpos
    (α : b.support) (γ : ι) (i : Φ.deletedIndex b α)
    (hinner : ⟪Φ.pairing.root γ,
      Φ.pairing.root (i : b.support)⟫_ℝ ≤ 0) :
    Φ.deletedRootReverseCoupling b α γ i = 0 ∨
      1 ≤ Φ.deletedRootReverseCoupling b α γ i := by
  letI : Φ.pairing.IsCrystallographic := Φ.isCrystallographic
  have hd : 0 < Φ.rootLengthHalf γ := Φ.rootLengthHalf_pos γ
  have hformula := Φ.inner_root_deletedSimple_eq_neg_length_coupling b α γ i
  have hcoupling : 0 ≤ Φ.deletedRootReverseCoupling b α γ i := by
    nlinarith
  have hint : Φ.pairing.pairingIn ℤ (i : b.support) γ ≤ 0 := by
    rw [EuclideanRootSystem.deletedRootReverseCoupling,
      ← Φ.pairing.algebraMap_pairingIn ℤ] at hcoupling
    change 0 ≤ -(Φ.pairing.pairingIn ℤ (i : b.support) γ : ℝ) at hcoupling
    exact_mod_cast (show
      (Φ.pairing.pairingIn ℤ (i : b.support) γ : ℝ) ≤ 0 by linarith)
  by_cases hzero : Φ.pairing.pairingIn ℤ (i : b.support) γ = 0
  · left
    rw [EuclideanRootSystem.deletedRootReverseCoupling,
      ← Φ.pairing.algebraMap_pairingIn ℤ, hzero, map_zero, neg_zero]
  · right
    have hone : 1 ≤ -Φ.pairing.pairingIn ℤ (i : b.support) γ := by
      omega
    rw [EuclideanRootSystem.deletedRootReverseCoupling,
      ← Φ.pairing.algebraMap_pairingIn ℤ]
    change 1 ≤ -(Φ.pairing.pairingIn ℤ (i : b.support) γ : ℝ)
    exact_mod_cast hone

noncomputable def EuclideanRootSystem.deletedProjectionOfRoot
    (α : b.support) (γ : ι) : Φ.deletedSubspace b α :=
  (Φ.deletedSubspace b α).orthogonalProjectionOnto (Φ.pairing.root γ)

omit [Nonempty ι] in
theorem EuclideanRootSystem.deletedProjectionOfRoot_eq_neg_sum_coupling_dual
    (α : b.support) (γ : ι) :
    Φ.deletedProjectionOfRoot b α γ =
      ∑ i : Φ.deletedIndex b α,
        -(Φ.rootLengthHalf γ * Φ.deletedRootReverseCoupling b α γ i) •
          Φ.deletedSimpleDualBasis b α i := by
  have hdual (i j : Φ.deletedIndex b α) :
      ⟪Φ.deletedSimpleDualBasis b α i, Φ.deletedSimpleBasis b α j⟫_ℝ =
        if i = j then 1 else 0 := by
    simpa [eq_comm] using Φ.inner_deletedDual_deletedSimple b α i j
  have hexpansion := sum_inner_smul_of_inner_dual_basis
    (Φ.deletedSimpleBasis b α)
    (fun i => Φ.deletedSimpleDualBasis b α i) hdual
    (Φ.deletedProjectionOfRoot b α γ)
  rw [← hexpansion]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  calc
    ⟪Φ.deletedProjectionOfRoot b α γ,
        Φ.deletedSimpleBasis b α i⟫_ℝ =
        ⟪Φ.pairing.root γ,
          (Φ.deletedSimpleBasis b α i : Φ.deletedSubspace b α)⟫_ℝ := by
      exact (Φ.deletedSubspace b α).inner_orthogonalProjectionOnto_eq_of_mem_right
        (Φ.deletedSimpleBasis b α i) (Φ.pairing.root γ)
    _ = ⟪Φ.pairing.root γ, Φ.pairing.root (i : b.support)⟫_ℝ := by
      rw [Φ.deletedSimpleBasis_coe_apply b α i]
    _ = -(Φ.rootLengthHalf γ *
        Φ.deletedRootReverseCoupling b α γ i) :=
      Φ.inner_root_deletedSimple_eq_neg_length_coupling b α γ i

omit [Nonempty ι] in
theorem EuclideanRootSystem.deletedProjectionOfRoot_gauge_le_of_antidominant
    (α : b.support) (γ : ι) [Nonempty (Φ.deletedIndex b α)]
    (hanti : ∀ i : Φ.deletedIndex b α,
      ⟪Φ.pairing.root γ, Φ.pairing.root (i : b.support)⟫_ℝ ≤ 0) :
    gauge (Φ.deletedRootPolytope b α) (-Φ.deletedProjectionOfRoot b α γ) ≤
      Φ.rootLengthHalf γ *
        ∑ i : Φ.deletedIndex b α,
          Φ.deletedRootReverseCoupling b α γ i *
            ‖Φ.deletedSimpleDualBasis b α i‖ ^ 2 := by
  let dγ := Φ.rootLengthHalf γ
  let s : Φ.deletedIndex b α → ℝ := fun i =>
    Φ.deletedRootReverseCoupling b α γ i
  let h : Φ.deletedIndex b α → ℝ := fun i =>
    ‖Φ.deletedSimpleDualBasis b α i‖ ^ 2
  let x : Φ.deletedIndex b α → Φ.deletedSubspace b α := fun i =>
    (dγ * s i) • Φ.deletedSimpleDualBasis b α i
  let r : Φ.deletedIndex b α → ℝ := fun i => dγ * s i * h i
  have hdγ : 0 < dγ := Φ.rootLengthHalf_pos γ
  have hs (i : Φ.deletedIndex b α) : 0 ≤ s i := by
    rcases Φ.deletedRootReverseCoupling_zero_or_one_le_of_inner_nonpos
      b α γ i (hanti i) with hzero | hone
    · simp [s, hzero]
    · exact hone.trans' zero_le_one
  have hr (i : Φ.deletedIndex b α) : 0 ≤ r i := by
    exact mul_nonneg (mul_nonneg hdγ.le (hs i)) (sq_nonneg _)
  have hx (i : Φ.deletedIndex b α) :
      x i ∈ r i • Φ.deletedRootPolytope b α := by
    let di := Φ.rootLengthHalf (i : b.support)
    let hi := ‖Φ.deletedSimpleDualBasis b α i‖ ^ 2
    let qi := dγ * s i / di
    have hdi : 0 < di := Φ.rootLengthHalf_pos (i : b.support)
    rcases Φ.deletedFundamentalWeight_mem_smul_rootPolytope b α i with
      ⟨z, hz, hzω⟩
    refine ⟨z, hz, ?_⟩
    have hscaled := congrArg (fun v : Φ.deletedSubspace b α => qi • v) hzω
    have hqdi : qi * di = dγ * s i := by
      dsimp [qi]
      field_simp [hdi.ne']
    rw [EuclideanRootSystem.deletedFundamentalWeight,
      smul_smul, smul_smul, ← mul_assoc, hqdi] at hscaled
    change r i • z = x i
    simpa [r, x, h, hi, s, di, mul_assoc] using hscaled
  have hsumMem := finset_sum_mem_sum_smul_of_mem_smul
    (Φ.deletedRootPolytope b α)
    (convex_convexHull ℝ (Φ.deletedRootSet b α))
    (Φ.zero_mem_deletedRootPolytope b α)
    Finset.univ r x
    (fun i hi => hr i) (fun i hi => hx i)
  have hnegProjection :
      -Φ.deletedProjectionOfRoot b α γ =
        ∑ i : Φ.deletedIndex b α, x i := by
    rw [Φ.deletedProjectionOfRoot_eq_neg_sum_coupling_dual b α γ]
    simp [x, dγ, s]
  have hsumR : (∑ i : Φ.deletedIndex b α, r i) =
      dγ * ∑ i : Φ.deletedIndex b α, s i * h i := by
    simp [r, Finset.mul_sum, mul_assoc]
  apply gauge_le_of_mem
    (mul_nonneg hdγ.le (Finset.sum_nonneg fun i hi =>
      mul_nonneg (hs i) (sq_nonneg _)))
  rw [hnegProjection, ← hsumR]
  exact hsumMem

omit [Nonempty ι] in
theorem EuclideanRootSystem.deletedRoot_projection_gauge_lt_two_of_antidominant
    (α : b.support) (γ : ι) [Nonempty (Φ.deletedIndex b α)]
    (hγU : Φ.pairing.root γ ∉ Φ.deletedSubspace b α)
    (hanti : ∀ i : Φ.deletedIndex b α,
      ⟪Φ.pairing.root γ, Φ.pairing.root (i : b.support)⟫_ℝ ≤ 0) :
    gauge (Φ.deletedRootPolytope b α)
      (Φ.deletedProjectionOfRoot b α γ) < 2 := by
  let s : Φ.deletedIndex b α → ℝ := fun i =>
    Φ.deletedRootReverseCoupling b α γ i
  have hsnonneg (i : Φ.deletedIndex b α) : 0 ≤ s i := by
    rcases Φ.deletedRootReverseCoupling_zero_or_one_le_of_inner_nonpos
      b α γ i (hanti i) with hzero | hone
    · simp [s, hzero]
    · exact hone.trans' zero_le_one
  have hneg : gauge (Φ.deletedRootPolytope b α)
      (-Φ.deletedProjectionOfRoot b α γ) < 2 := by
    apply deletedRoot_factorTwo_of_dualBasis_and_gauge_bound
      (Φ.deletedSubspace b α)
      (Φ.deletedSimpleBasis b α)
      (fun i => Φ.deletedSimpleDualBasis b α i)
      (Φ.pairing.root γ)
      (Φ.rootLengthHalf γ)
      (gauge (Φ.deletedRootPolytope b α)
        (-Φ.deletedProjectionOfRoot b α γ))
      s
    · intro i j
      simpa [eq_comm] using Φ.inner_deletedDual_deletedSimple b α i j
    · intro i
      simpa only [Φ.deletedSimpleBasis_coe_apply b α] using
        Φ.inner_root_deletedSimple_eq_neg_length_coupling b α γ i
    · intro i j hij
      exact mul_nonneg
        (mul_nonneg (hsnonneg i) (hsnonneg j))
        (Φ.inner_deletedSimpleDualBasis_nonneg b α i j)
    · exact hγU
    · exact Φ.rootLengthHalf_pos γ
    · intro i
      exact Φ.deletedRootReverseCoupling_zero_or_one_le_of_inner_nonpos
        b α γ i (hanti i)
    · unfold EuclideanRootSystem.rootLengthHalf
      ring
    · exact Φ.deletedProjectionOfRoot_gauge_le_of_antidominant
        b α γ hanti
  rw [← gauge_neg (fun x hx => Φ.deletedRootPolytope_neg_mem b α hx)
    (Φ.deletedProjectionOfRoot b α γ)]
  exact hneg

omit [Nonempty ι] in
theorem EuclideanRootSystem.deletedRoot_projection_gauge_le_norm_sq_div_of_antidominant
    (α : b.support) (γ : ι) [Nonempty (Φ.deletedIndex b α)]
    (hanti : ∀ i : Φ.deletedIndex b α,
      ⟪Φ.pairing.root γ, Φ.pairing.root (i : b.support)⟫_ℝ ≤ 0) :
    gauge (Φ.deletedRootPolytope b α)
        (Φ.deletedProjectionOfRoot b α γ) ≤
      ‖Φ.deletedProjectionOfRoot b α γ‖ ^ 2 /
        Φ.rootLengthHalf γ := by
  let s : Φ.deletedIndex b α → ℝ := fun i =>
    Φ.deletedRootReverseCoupling b α γ i
  have hsnonneg (i : Φ.deletedIndex b α) : 0 ≤ s i := by
    rcases Φ.deletedRootReverseCoupling_zero_or_one_le_of_inner_nonpos
      b α γ i (hanti i) with hzero | hone
    · simp [s, hzero]
    · exact hone.trans' zero_le_one
  have hneg := deletedRoot_gauge_le_projection_norm_div_of_dualBasis_and_gauge_bound
    (Φ.deletedSubspace b α)
    (Φ.deletedSimpleBasis b α)
    (fun i => Φ.deletedSimpleDualBasis b α i)
    (Φ.pairing.root γ)
    (Φ.rootLengthHalf γ)
    (gauge (Φ.deletedRootPolytope b α)
      (-Φ.deletedProjectionOfRoot b α γ))
    s
    (fun i j => by
      simpa [eq_comm] using Φ.inner_deletedDual_deletedSimple b α i j)
    (fun i => by
      simpa only [Φ.deletedSimpleBasis_coe_apply b α] using
        Φ.inner_root_deletedSimple_eq_neg_length_coupling b α γ i)
    (fun i j hij =>
      mul_nonneg (mul_nonneg (hsnonneg i) (hsnonneg j))
        (Φ.inner_deletedSimpleDualBasis_nonneg b α i j))
    (Φ.rootLengthHalf_pos γ)
    (fun i => Φ.deletedRootReverseCoupling_zero_or_one_le_of_inner_nonpos
      b α γ i (hanti i))
    (Φ.deletedProjectionOfRoot_gauge_le_of_antidominant b α γ hanti)
  rw [gauge_neg (fun x hx => Φ.deletedRootPolytope_neg_mem b α hx)] at hneg
  simpa [EuclideanRootSystem.deletedProjectionOfRoot] using hneg

end RootPolytopeProjections
