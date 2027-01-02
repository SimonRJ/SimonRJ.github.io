import RootPolytopeProjections.PublicationTheorem

/-!
# The factor of one slice

`Φ` is an irreducible crystallographic root system in a Euclidean space and `U ≠ 0` a subspace
spanned by roots.  The factor `κ(Φ,U)` is the least `κ ≥ 1` such that the orthogonal projection of
the root polytope of `Φ` lies in `κ` times the root polytope of `Φ ∩ U`.

The result of this file: `κ(Φ,U)` is the largest of `1` and the numbers
`2 - 2 * dist(α, U)² / |α|²`, where `α` runs over the long roots outside `U`.

The upper bound uses Alex Chengyu Li's inequality
`EuclideanRootSystem.rootSubspace_projection_mem_smul_and_le_norm_sq_div`.
-/

namespace RootPolytopeProjections

open Module Set
open scoped BigOperators InnerProductSpace Pointwise

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

namespace EuclideanRootSystem

variable (Φ : EuclideanRootSystem ι E)

/-- A root is long if no root is longer. -/
def IsLong (i : ι) : Prop := ∀ j, ‖Φ.pairing.root j‖ ≤ ‖Φ.pairing.root i‖

/-- All `κ ≥ 1` for which `κ` times the small root polytope covers the projected one. -/
def dilations (U : Submodule ℝ E) (h : Φ.IsRootSpanned U) : Set ℝ :=
  {κ | 1 ≤ κ ∧ U.orthogonalProjectionOnto '' Φ.rootPolytope ⊆
    κ • (Φ.rootSubsystem U h).rootPolytope}

/-- The factor `κ(Φ,U)` of a slice: the least of these numbers. -/
noncomputable def kappaSlice (U : Submodule ℝ E) (h : Φ.IsRootSpanned U) : ℝ :=
  sInf (Φ.dilations U h)

/-- The candidates for the factor: `1` and `2 - 2 * dist(α, U)² / |α|²` for long `α ∉ U`. -/
def sliceCandidates (U : Submodule ℝ E) : Set ℝ :=
  {1} ∪ {x | ∃ i, Φ.IsLong i ∧ Φ.pairing.root i ∉ U ∧
    x = 2 - 2 * Metric.infDist (Φ.pairing.root i) U ^ 2 / ‖Φ.pairing.root i‖ ^ 2}

/-! ## Roots and inner products -/

omit [Fintype ι] [FiniteDimensional ℝ E] in
theorem root_normSq_pos (i : ι) : 0 < ‖Φ.pairing.root i‖ ^ 2 := by
  letI := Φ.isRootSystem
  exact sq_pos_of_pos (norm_pos_iff.mpr (Φ.pairing.ne_zero i))

omit [Fintype ι] [FiniteDimensional ℝ E] in
/-- `2 (α, β) = n |β|²` with an integer `n`. -/
theorem exists_int_two_inner (i j : ι) : ∃ n : ℤ, (n : ℝ) = Φ.pairing.pairing i j ∧
    2 * ⟪Φ.pairing.root i, Φ.pairing.root j⟫_ℝ = n * ‖Φ.pairing.root j‖ ^ 2 := by
  letI := Φ.isCrystallographic
  have hn : ((Φ.pairing.pairingIn ℤ i j : ℤ) : ℝ) = Φ.pairing.pairing i j := by
    simpa using Φ.pairing.algebraMap_pairingIn (S := ℤ) i j
  refine ⟨Φ.pairing.pairingIn ℤ i j, hn, ?_⟩
  have h := Φ.innerInvariantForm.two_mul_apply_root_root i j
  rw [Φ.innerInvariantForm_apply, Φ.innerInvariantForm_apply, real_inner_self_eq_norm_sq] at h
  rw [hn]; exact h

omit [Fintype ι] [FiniteDimensional ℝ E] in
theorem exists_neg (i : ι) : ∃ j, Φ.pairing.root j = -Φ.pairing.root i := by
  letI := Φ.pairing.indexNeg
  exact ⟨-i, by simp⟩

omit [Fintype ι] [FiniteDimensional ℝ E] in
/-- The mirror image of a root is a root of the same length. -/
theorem exists_reflect (i j : ι) : ∃ l, Φ.pairing.root l =
      Φ.pairing.root j - Φ.pairing.pairing j i • Φ.pairing.root i ∧
    ‖Φ.pairing.root l‖ = ‖Φ.pairing.root j‖ := by
  refine ⟨Φ.pairing.reflectionPerm i j, ?_, ?_⟩
  · rw [Φ.pairing.root_reflectionPerm, Φ.pairing.reflection_apply_root]
  · obtain ⟨n, hn, h⟩ := Φ.exists_int_two_inner j i
    rw [hn] at h
    have hsq : ‖Φ.pairing.root (Φ.pairing.reflectionPerm i j)‖ ^ 2 = ‖Φ.pairing.root j‖ ^ 2 := by
      rw [Φ.pairing.root_reflectionPerm, Φ.pairing.reflection_apply_root, norm_sub_sq_real,
        real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      linear_combination (-Φ.pairing.pairing j i) * h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

omit [Fintype ι] [FiniteDimensional ℝ E] in
/-- A long root `α` and another root `β` satisfy `2 (β, α) ≤ |α|²`. -/
theorem two_inner_le_of_isLong {i j : ι} (hi : Φ.IsLong i) (hji : j ≠ i) :
    2 * ⟪Φ.pairing.root j, Φ.pairing.root i⟫_ℝ ≤ ‖Φ.pairing.root i‖ ^ 2 := by
  obtain ⟨n, -, h⟩ := Φ.exists_int_two_inner j i
  have hpos := Φ.root_normSq_pos i
  rcases le_or_gt n 1 with hn | hn
  · have : (n : ℝ) ≤ 1 := by exact_mod_cast hn
    nlinarith
  · exfalso
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hle : ‖Φ.pairing.root j‖ ^ 2 ≤ ‖Φ.pairing.root i‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hi j) 2
    have hsq := norm_sub_sq_real (Φ.pairing.root j) (Φ.pairing.root i)
    have h0 : ‖Φ.pairing.root j - Φ.pairing.root i‖ ^ 2 ≤ 0 := by nlinarith
    have h1 : Φ.pairing.root j - Φ.pairing.root i = 0 := by
      rw [← norm_eq_zero]
      nlinarith [norm_nonneg (Φ.pairing.root j - Φ.pairing.root i)]
    exact hji (Φ.pairing.root.injective (sub_eq_zero.mp h1))

omit [FiniteDimensional ℝ E] in
theorem exists_isLong [Nonempty ι] : ∃ i, Φ.IsLong i :=
  Finite.exists_max fun i => ‖Φ.pairing.root i‖

omit [Fintype ι] [FiniteDimensional ℝ E] in
/-- In an irreducible root system some long root is not perpendicular to a given root. -/
theorem exists_isLong_inner_pos [Φ.pairing.IsIrreducible] {i : ι} (hi : Φ.IsLong i) (j : ι) :
    ∃ k, Φ.IsLong k ∧ 0 < ⟪Φ.pairing.root j, Φ.pairing.root k⟫_ℝ := by
  obtain ⟨k, hk, hne⟩ :=
    Φ.pairing.exists_form_eq_form_and_form_ne_zero Φ.innerInvariantForm j i
  simp only [Φ.innerInvariantForm_apply, real_inner_self_eq_norm_sq] at hk hne
  have hk' : ‖Φ.pairing.root k‖ = ‖Φ.pairing.root i‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hk
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · obtain ⟨l, hl⟩ := Φ.exists_neg k
    refine ⟨l, fun m => ?_, ?_⟩
    · rw [hl, norm_neg, hk']; exact hi m
    · rw [hl, inner_neg_right]; linarith
  · exact ⟨k, fun m => by rw [hk']; exact hi m, hpos⟩

omit [FiniteDimensional ℝ E] in
/-- A convex set that contains the long roots contains all roots. -/
theorem root_mem_of_isLong_mem [Nonempty ι] [Φ.pairing.IsIrreducible] {S : Set E}
    (hS : Convex ℝ S) (hlong : ∀ i, Φ.IsLong i → Φ.pairing.root i ∈ S) (j : ι) :
    Φ.pairing.root j ∈ S := by
  by_cases hj : Φ.IsLong j
  · exact hlong j hj
  obtain ⟨i, hi⟩ := Φ.exists_isLong
  obtain ⟨k, hk, hpos⟩ := Φ.exists_isLong_inner_pos hi j
  have hjk : ‖Φ.pairing.root j‖ ^ 2 < ‖Φ.pairing.root k‖ ^ 2 := by
    refine pow_lt_pow_left₀ (lt_of_le_of_ne (hk j) fun h => hj fun m => ?_) (norm_nonneg _) two_ne_zero
    rw [h]; exact hk m
  obtain ⟨m, hm, h1⟩ := Φ.exists_int_two_inner k j
  obtain ⟨n, -, h2⟩ := Φ.exists_int_two_inner j k
  have hj0 := Φ.root_normSq_pos j
  have hk0 := Φ.root_normSq_pos k
  rw [real_inner_comm] at h1
  have hn : (1 : ℝ) ≤ n := by
    have : (0 : ℝ) < n := by
      by_contra hcon
      nlinarith [not_lt.mp hcon]
    exact_mod_cast this
  have hm2 : (2 : ℝ) ≤ m := by
    have : (1 : ℝ) < m := by
      by_contra hcon
      nlinarith [not_lt.mp hcon]
    exact_mod_cast this
  obtain ⟨l, hl, hnorm⟩ := Φ.exists_reflect j k
  obtain ⟨l', hl'⟩ := Φ.exists_neg l
  obtain ⟨k', hk'⟩ := Φ.exists_neg k
  have ml' : Φ.pairing.root l' ∈ S := hlong l' fun q => by rw [hl', norm_neg, hnorm]; exact hk q
  have mk' : Φ.pairing.root k' ∈ S := hlong k' fun q => by rw [hk', norm_neg]; exact hk q
  have h0 : (0 : E) ∈ S := by
    have := hS (hlong k hk) mk' (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simpa [hk'] using this
  have hmid := hS (hlong k hk) ml' (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hfin := hS.smul_mem_of_zero_mem h0 hmid
    (show (2 / (m : ℝ)) ∈ Set.Icc (0 : ℝ) 1 from
      ⟨by positivity, (div_le_one (by linarith)).2 hm2⟩)
  have hm0 : (m : ℝ) ≠ 0 := by linarith
  convert hfin using 1
  rw [hl', hl, ← hm]
  have : (1 / 2 : ℝ) • Φ.pairing.root k + (1 / 2 : ℝ) •
      -(Φ.pairing.root k - (m : ℝ) • Φ.pairing.root j) = ((m : ℝ) / 2) • Φ.pairing.root j := by
    module
  rw [this, smul_smul]
  rw [show 2 / (m : ℝ) * (m / 2) = 1 by field_simp, one_smul]

/-! ## Distance and projection -/

omit [Fintype ι] in
/-- Pythagoras: `|πα|² = |α|² - dist(α, U)²`. -/
theorem _root_.RootPolytopeProjections.normSq_projection_eq (U : Submodule ℝ E) (x : E) :
    ‖U.orthogonalProjectionOnto x‖ ^ 2 = ‖x‖ ^ 2 - Metric.infDist x U ^ 2 := by
  have h1 : Metric.infDist x U = ‖x - U.starProjection x‖ := by
    rw [U.starProjection_minimal x, Metric.infDist_eq_iInf]
    simp only [dist_eq_norm]
    rfl
  have h2 := U.norm_sq_eq_add_norm_sq_starProjection x
  have h3 : ‖U.orthogonalProjectionOnto x‖ = ‖U.starProjection x‖ := rfl
  have h4 : Uᗮ.starProjection x = x - U.starProjection x := U.starProjection_orthogonal_val x
  rw [h1, h3]
  rw [h4] at h2
  simp only [pow_two] at h2 ⊢
  linarith

omit [Fintype ι] in
theorem candidate_eq (U : Submodule ℝ E) (i : ι) :
    2 - 2 * Metric.infDist (Φ.pairing.root i) U ^ 2 / ‖Φ.pairing.root i‖ ^ 2 =
      2 * ‖U.orthogonalProjectionOnto (Φ.pairing.root i)‖ ^ 2 / ‖Φ.pairing.root i‖ ^ 2 := by
  have := (Φ.root_normSq_pos i).ne'
  rw [normSq_projection_eq, mul_sub, sub_div, mul_div_assoc 2 (‖Φ.pairing.root i‖ ^ 2), div_self this,
    mul_one]

/-! ## The factor of a slice -/

/-- The linear form `2 (πα, ·) / |α|²` is at most `1` on the small root polytope. -/
theorem two_inner_projection_le (U : Submodule ℝ E) (h : Φ.IsRootSpanned U) {i : ι}
    (hi : Φ.IsLong i) (hU : Φ.pairing.root i ∉ U) {z : U}
    (hz : z ∈ (Φ.rootSubsystem U h).rootPolytope) :
    2 * ⟪U.orthogonalProjectionOnto (Φ.pairing.root i), z⟫_ℝ ≤ ‖Φ.pairing.root i‖ ^ 2 := by
  have hconv : Convex ℝ {z : U | ⟪U.orthogonalProjectionOnto (Φ.pairing.root i), z⟫_ℝ ≤
      ‖Φ.pairing.root i‖ ^ 2 / 2} :=
    convex_halfSpace_le (innerₛₗ ℝ (U.orthogonalProjectionOnto (Φ.pairing.root i))).isLinear _
  have hmem := convexHull_min (t := {z : U | ⟪U.orthogonalProjectionOnto (Φ.pairing.root i), z⟫_ℝ ≤
      ‖Φ.pairing.root i‖ ^ 2 / 2}) ?_ hconv hz
  · have : ⟪U.orthogonalProjectionOnto (Φ.pairing.root i), z⟫_ℝ ≤
      ‖Φ.pairing.root i‖ ^ 2 / 2 := hmem
    linarith
  · rintro _ ⟨j, rfl⟩
    have hj : ((Φ.rootSubsystem U h).pairing.root j : E) = Φ.pairing.root (j : ι) := rfl
    have hne : (j : ι) ≠ i := fun hji => hU (hji ▸ j.property)
    have := Φ.two_inner_le_of_isLong hi hne
    change ⟪U.orthogonalProjectionOnto (Φ.pairing.root i), _⟫_ℝ ≤ _
    rw [U.inner_orthogonalProjectionOnto_eq_of_mem_right, hj, real_inner_comm]
    linarith

/-- Which dilations cover the projection: it is enough to look at the long roots outside `U`. -/
theorem mem_dilations_iff [Nonempty ι] [Φ.pairing.IsIrreducible] (U : Submodule ℝ E)
    (h : Φ.IsRootSpanned U) (hU : U ≠ ⊥) {κ : ℝ} (hκ : 1 ≤ κ) :
    κ ∈ Φ.dilations U h ↔ ∀ i, Φ.IsLong i → Φ.pairing.root i ∉ U →
      2 * ‖U.orthogonalProjectionOnto (Φ.pairing.root i)‖ ^ 2 / ‖Φ.pairing.root i‖ ^ 2 ≤ κ := by
  classical
  constructor
  · rintro ⟨-, hsub⟩ i hi hiU
    obtain ⟨z, hz, hzeq⟩ := hsub ⟨Φ.pairing.root i,
      subset_convexHull ℝ _ (Φ.root_mem_rootSet i), rfl⟩
    have hzeq' : κ • z = U.orthogonalProjectionOnto (Φ.pairing.root i) := hzeq
    have hle := Φ.two_inner_projection_le U h hi hiU hz
    rw [div_le_iff₀ (Φ.root_normSq_pos i)]
    have : ‖U.orthogonalProjectionOnto (Φ.pairing.root i)‖ ^ 2 =
        κ * ⟪U.orthogonalProjectionOnto (Φ.pairing.root i), z⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_smul_right, hzeq']
    rw [this]
    nlinarith
  · intro hall
    haveI : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hU
    let Ψ := Φ.rootSubsystem U h
    letI : Ψ.pairing.IsRootSystem := Ψ.isRootSystem
    letI : Ψ.pairing.IsCrystallographic := Ψ.isCrystallographic
    letI : Ψ.pairing.IsReduced := Ψ.isReduced
    letI : Fintype (Φ.subsystemIndex U) := Fintype.ofFinite _
    haveI : Nonempty (Φ.subsystemIndex U) := Φ.subsystemIndex_nonempty U h
    obtain ⟨bU⟩ := Ψ.pairing.nonempty_base
    haveI : Nonempty bU.support := bU.toWeightBasis.index_nonempty
    have hzero : (0 : U) ∈ Ψ.rootPolytope := Ψ.zero_mem_rootPolytope bU
    have hconv : Convex ℝ {v : E | U.orthogonalProjectionOnto v ∈ κ • Ψ.rootPolytope} :=
      ((convex_convexHull ℝ Ψ.rootSet).smul κ).linear_preimage
        U.orthogonalProjectionOnto.toLinearMap
    have hκ0 : 0 < κ := by linarith
    have hlong : ∀ i, Φ.IsLong i →
        Φ.pairing.root i ∈ {v : E | U.orthogonalProjectionOnto v ∈ κ • Ψ.rootPolytope} := by
      intro i hi
      by_cases hiU : Φ.pairing.root i ∈ U
      · have hp : U.orthogonalProjectionOnto (Φ.pairing.root i) =
            Ψ.pairing.root ⟨i, hiU⟩ :=
          U.orthogonalProjectionOnto_mem_subspace_eq_self ⟨Φ.pairing.root i, hiU⟩
        have h1 : U.orthogonalProjectionOnto (Φ.pairing.root i) ∈ (1 : ℝ) • Ψ.rootPolytope := by
          rw [one_smul, hp]
          exact subset_convexHull ℝ _ (Ψ.root_mem_rootSet _)
        exact mem_smul_of_mem_smul_of_nonneg_le (convex_convexHull ℝ _) hzero zero_le_one hκ0 hκ h1
      · obtain ⟨r, hr0, hr, hrle⟩ :=
          Φ.rootSubspace_projection_mem_smul_and_le_norm_sq_div U h i
        refine mem_smul_of_mem_smul_of_nonneg_le (convex_convexHull ℝ _) hzero hr0 hκ0
          (hrle.trans ?_) hr
        refine le_trans (le_of_eq ?_) (hall i hi hiU)
        unfold EuclideanRootSystem.rootLengthHalf
        have := (Φ.root_normSq_pos i).ne'
        field_simp
    refine ⟨hκ, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact convexHull_min (by rintro _ ⟨j, rfl⟩; exact Φ.root_mem_of_isLong_mem hconv hlong j)
      hconv hv

/-- **The factor of a slice.** `κ(Φ,U)` is the largest of `1` and the numbers
`2 - 2 * dist(α, U)² / |α|²` for the long roots `α` outside `U`. -/
theorem kappaSlice_isGreatest [Nonempty ι] [Φ.pairing.IsIrreducible] (U : Submodule ℝ E)
    (h : Φ.IsRootSpanned U) (hU : U ≠ ⊥) :
    IsGreatest (Φ.sliceCandidates U) (Φ.kappaSlice U h) ∧
      IsLeast (Φ.dilations U h) (Φ.kappaSlice U h) := by
  have hfin : (Φ.sliceCandidates U).Finite := by
    refine (Set.finite_singleton _).union
      ((Set.finite_range fun i : ι => 2 - 2 * Metric.infDist (Φ.pairing.root i) U ^ 2 /
        ‖Φ.pairing.root i‖ ^ 2).subset ?_)
    rintro _ ⟨i, -, -, rfl⟩
    exact ⟨i, rfl⟩
  obtain ⟨M, hM, hmax⟩ := hfin.exists_maximalFor id _ ⟨1, Or.inl rfl⟩
  have hup : ∀ x ∈ Φ.sliceCandidates U, x ≤ M := fun x hx => by
    rcases le_total x M with h' | h'
    · exact h'
    · exact hmax hx h'
  have h1 : 1 ≤ M := hup 1 (Or.inl rfl)
  have hleast : IsLeast (Φ.dilations U h) M := by
    constructor
    · rw [Φ.mem_dilations_iff U h hU h1]
      intro i hi hiU
      rw [← Φ.candidate_eq]
      exact hup _ (Or.inr ⟨i, hi, hiU, rfl⟩)
    · intro κ hκ
      rcases hM with hM1 | ⟨i, hi, hiU, hMi⟩
      · rw [hM1]; exact hκ.1
      · rw [hMi, Φ.candidate_eq]
        exact (Φ.mem_dilations_iff U h hU hκ.1).mp hκ i hi hiU
  have hk : Φ.kappaSlice U h = M := hleast.csInf_eq
  rw [hk]
  exact ⟨⟨hM, hup⟩, hleast⟩

end EuclideanRootSystem

end RootPolytopeProjections
