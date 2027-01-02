import Kappa.Slice
import RootPolytopeProjections.SimpleRootProjection

/-!
# The factor of the root system in terms of the fundamental weights

`κ(Φ)` is the largest factor of a slice.  With a base of simple roots, the fundamental weights
`ω_s` are defined by `2 (ω_s, α_t) / |α_t|² = δ_st`.  For irreducible `Φ` with long roots of
length `ℓ` the result is

`κ(Φ) = max (1, max_s (2 - ℓ² / (2 |ω_s|²)))`.

With the usual scaling `ℓ² = 2` this is `max (1, 2 - 1 / max_s |ω_s|²)`.
-/

namespace RootPolytopeProjections

open Module Set
open scoped BigOperators InnerProductSpace Pointwise

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

namespace EuclideanRootSystem

variable (Φ : EuclideanRootSystem ι E)

/-- The factors of all slices `U ≠ 0`. -/
def sliceValues : Set ℝ :=
  {x | ∃ (U : Submodule ℝ E) (h : Φ.IsRootSpanned U), U ≠ ⊥ ∧ x = Φ.kappaSlice U h}

/-- The factor `κ(Φ)`: the largest factor of a slice. -/
noncomputable def kappa : ℝ := sSup Φ.sliceValues

/-! ## Subspaces spanned by roots -/

omit [Fintype ι] [FiniteDimensional ℝ E] in
theorem isRootSpanned_iff (U : Submodule ℝ E) : Φ.IsRootSpanned U ↔
    Submodule.span ℝ (Φ.pairing.root '' {i | Φ.pairing.root i ∈ U}) = U := by
  have himg : U.subtype '' Set.range (Φ.subsystemRoot U) =
      Φ.pairing.root '' {i | Φ.pairing.root i ∈ U} := by
    ext x
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, i.property, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨_, ⟨⟨i, hi⟩, rfl⟩, rfl⟩
  have hmap : (Submodule.span ℝ (Set.range (Φ.subsystemRoot U))).map U.subtype =
      Submodule.span ℝ (Φ.pairing.root '' {i | Φ.pairing.root i ∈ U}) := by
    rw [Submodule.map_span, himg]
  unfold EuclideanRootSystem.IsRootSpanned
  constructor
  · intro h
    rw [← hmap, h, Submodule.map_top, Submodule.range_subtype]
  · intro h
    apply Submodule.map_injective_of_injective U.injective_subtype
    rw [hmap, h, Submodule.map_top, Submodule.range_subtype]

omit [Fintype ι] [FiniteDimensional ℝ E] in
theorem isRootSpanned_span (A : Set ι) :
    Φ.IsRootSpanned (Submodule.span ℝ (Φ.pairing.root '' A)) := by
  rw [Φ.isRootSpanned_iff]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact hi
  · exact Submodule.span_mono (Set.image_mono fun i hi =>
      Submodule.subset_span ⟨i, hi, rfl⟩)

/-! ## Coordinates with respect to the simple roots -/

variable [DecidableEq ι] (b : Φ.pairing.Base)

theorem sum_inner_dual_smul_root (x : E) :
    ∑ t : b.support, ⟪x, Φ.simpleRootDualBasis b t⟫_ℝ • Φ.pairing.root t = x := by
  refine sum_inner_smul_of_inner_dual_basis (Φ.simpleRootDualBasis b)
    (fun t => Φ.pairing.root (t : ι)) (fun i j => ?_) x
  rw [real_inner_comm, Φ.inner_simpleRootDualBasis_simpleRootBasis b j i]

theorem sum_inner_root_smul_dual (x : E) :
    ∑ t : b.support, ⟪x, Φ.pairing.root t⟫_ℝ • Φ.simpleRootDualBasis b t = x := by
  have := sum_inner_smul_of_inner_dual_basis (Φ.simpleRootBasis b)
    (fun t => Φ.simpleRootDualBasis b t) (fun i j => ?_) x
  · simpa using this
  · rw [Φ.simpleRootBasis_apply, Φ.inner_simpleRootDualBasis_simpleRootBasis b i j]
    simp only [eq_comm]

theorem inner_weight_root (s t : b.support) :
    ⟪Φ.pairing.root t, Φ.fundamentalWeight b s⟫_ℝ =
      if t = s then ‖Φ.pairing.root s‖ ^ 2 / 2 else 0 := by
  rw [real_inner_comm, Φ.inner_fundamentalWeight_simpleRoot b s t]
  rfl

theorem inner_weight_eq (x : E) (s : b.support) : ⟪x, Φ.fundamentalWeight b s⟫_ℝ =
    ‖Φ.pairing.root s‖ ^ 2 / 2 * ⟪x, Φ.simpleRootDualBasis b s⟫_ℝ := by
  unfold EuclideanRootSystem.fundamentalWeight EuclideanRootSystem.rootLengthHalf
  rw [real_inner_smul_right]

theorem weight_normSq_pos (s : b.support) : 0 < ‖Φ.fundamentalWeight b s‖ ^ 2 := by
  refine sq_pos_of_pos (norm_pos_iff.mpr fun h => ?_)
  have := Φ.inner_weight_root b s s
  rw [h, inner_zero_right, if_pos rfl] at this
  linarith [Φ.root_normSq_pos (s : ι)]

/-- The coroot of a root has integer coordinates, and they all have the same sign. -/
theorem weight_coordinates (i : ι) :
    (∀ s, ∃ n : ℕ, 2 * ⟪Φ.pairing.root i, Φ.fundamentalWeight b s⟫_ℝ =
      n * ‖Φ.pairing.root i‖ ^ 2) ∨
    (∀ s, ∃ n : ℕ, 2 * ⟪Φ.pairing.root i, Φ.fundamentalWeight b s⟫_ℝ =
      -(n * ‖Φ.pairing.root i‖ ^ 2)) := by
  have key : ∀ y ∈ AddSubmonoid.closure (Φ.pairing.coroot '' b.support), ∀ s : b.support,
      ∃ n : ℕ, Φ.pairing.toLinearMap (Φ.fundamentalWeight b s) y = n := by
    intro y hy
    induction hy using AddSubmonoid.closure_induction with
    | mem y hy =>
      obtain ⟨t, ht, rfl⟩ := hy
      intro s
      have h := Φ.coroot_apply_mul_root_normSq b t (Φ.fundamentalWeight b s)
      change Φ.pairing.toLinearMap (Φ.fundamentalWeight b s) (Φ.pairing.coroot t) * _ = _ at h
      have h2 := Φ.inner_weight_root b s ⟨t, ht⟩
      rw [real_inner_comm] at h2
      have hpos := Φ.root_normSq_pos t
      by_cases hts : (⟨t, ht⟩ : b.support) = s
      · refine ⟨1, ?_⟩
        subst hts
        rw [if_pos rfl] at h2
        rw [h2] at h
        have : Φ.pairing.toLinearMap (Φ.fundamentalWeight b ⟨t, ht⟩) (Φ.pairing.coroot t) *
            ‖Φ.pairing.root t‖ ^ 2 = 1 * ‖Φ.pairing.root t‖ ^ 2 := by rw [h]; ring
        simpa using mul_right_cancel₀ hpos.ne' this
      · refine ⟨0, ?_⟩
        rw [if_neg hts] at h2
        rw [h2, mul_zero] at h
        simpa using (mul_eq_zero.mp h).resolve_right hpos.ne'
    | zero => intro s; exact ⟨0, by simp⟩
    | add y z _ _ hy hz =>
      intro s
      obtain ⟨m, hm⟩ := hy s
      obtain ⟨n, hn⟩ := hz s
      exact ⟨m + n, by rw [map_add, hm, hn]; push_cast; ring⟩
  have hform : ∀ s : b.support, 2 * ⟪Φ.pairing.root i, Φ.fundamentalWeight b s⟫_ℝ =
      Φ.pairing.toLinearMap (Φ.fundamentalWeight b s) (Φ.pairing.coroot i) *
        ‖Φ.pairing.root i‖ ^ 2 := by
    intro s
    have h := Φ.coroot_apply_mul_root_normSq b i (Φ.fundamentalWeight b s)
    rw [real_inner_comm] at h
    exact h.symm
  rcases b.coroot_mem_or_neg_mem i with h | h
  · left
    intro s
    obtain ⟨n, hn⟩ := key _ h s
    exact ⟨n, by rw [hform s, hn]⟩
  · right
    intro s
    obtain ⟨n, hn⟩ := key _ h s
    refine ⟨n, ?_⟩
    rw [map_neg] at hn
    rw [hform s, ← hn]; ring

/-! ## A long root with coordinate one -/

/-- For every simple root `α_s` some long root `α` has `2 (α, ω_s) = |α|²`. -/
theorem exists_isLong_coordinate_one [Nonempty ι] [Φ.pairing.IsIrreducible] (s : b.support) :
    ∃ i, Φ.IsLong i ∧
      2 * ⟪Φ.pairing.root i, Φ.fundamentalWeight b s⟫_ℝ = ‖Φ.pairing.root i‖ ^ 2 := by
  classical
  have hlongEq : ∀ {i l : ι}, Φ.IsLong i → ‖Φ.pairing.root l‖ = ‖Φ.pairing.root i‖ →
      Φ.IsLong l := fun hi h q => by rw [h]; exact hi q
  -- some long root is not perpendicular to `ω_s`
  have hne : ∃ i, Φ.IsLong i ∧ 0 < ⟪Φ.pairing.root i, Φ.fundamentalWeight b s⟫_ℝ := by
    have hz : ∃ i, Φ.IsLong i ∧ ⟪Φ.pairing.root i, Φ.fundamentalWeight b s⟫_ℝ ≠ 0 := by
      obtain ⟨i₀, hi₀⟩ := Φ.exists_isLong
      obtain ⟨k, hk, hpos⟩ := Φ.exists_isLong_inner_pos hi₀ (s : ι)
      by_contra! hcon
      obtain ⟨l, hl, hnorm⟩ := Φ.exists_reflect (s : ι) k
      have h1 := hcon k hk
      have h2 := hcon l (hlongEq hk hnorm)
      rw [hl, inner_sub_left, real_inner_smul_left, h1, Φ.inner_weight_root b s s,
        if_pos rfl] at h2
      obtain ⟨n, hn, h3⟩ := Φ.exists_int_two_inner k (s : ι)
      have hs := Φ.root_normSq_pos (s : ι)
      have h4 : Φ.pairing.pairing k s = 0 := by
        by_contra h5
        have : Φ.pairing.pairing k s * (‖Φ.pairing.root (s : ι)‖ ^ 2 / 2) = 0 := by linarith
        rcases mul_eq_zero.mp this with h6 | h6
        · exact h5 h6
        · linarith
      rw [hn, h4, zero_mul, real_inner_comm] at h3
      linarith
    obtain ⟨i, hi, h0⟩ := hz
    rcases lt_or_gt_of_ne h0 with h | h
    · obtain ⟨j, hj⟩ := Φ.exists_neg i
      refine ⟨j, hlongEq hi (by rw [hj, norm_neg]), ?_⟩
      rw [hj, inner_neg_left]; linarith
    · exact ⟨i, hi, h⟩
  -- among them take one of least height
  let F : Finset ι := Finset.univ.filter fun i =>
    Φ.IsLong i ∧ 0 < ⟪Φ.pairing.root i, Φ.fundamentalWeight b s⟫_ℝ
  have hF : F.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, by simpa [F] using hi⟩
  obtain ⟨i, hiF, hmin⟩ := F.exists_min_image
    (fun i => ⟪Φ.pairing.root i, Φ.weylHeightVector b⟫_ℝ) hF
  obtain ⟨hi, hipos⟩ : Φ.IsLong i ∧ 0 < ⟪Φ.pairing.root i, Φ.fundamentalWeight b s⟫_ℝ := by
    simpa [F] using hiF
  refine ⟨i, hi, ?_⟩
  have hi0 := Φ.root_normSq_pos i
  -- its coordinates are natural numbers
  have hnat : ∀ t, ∃ n : ℕ, 2 * ⟪Φ.pairing.root i, Φ.fundamentalWeight b t⟫_ℝ =
      n * ‖Φ.pairing.root i‖ ^ 2 := by
    rcases Φ.weight_coordinates b i with h | h
    · exact h
    · obtain ⟨n, hn⟩ := h s
      have : (0 : ℝ) ≤ n * ‖Φ.pairing.root i‖ ^ 2 := by positivity
      linarith
  -- some simple root makes an acute angle with it
  obtain ⟨t, ht⟩ : ∃ t : b.support, 0 < ⟪Φ.pairing.root i, Φ.pairing.root t⟫_ℝ := by
    by_contra! hcon
    have hsum : ⟪Φ.pairing.root i, Φ.pairing.root i⟫_ℝ = ∑ t : b.support,
        ⟪Φ.pairing.root i, Φ.simpleRootDualBasis b t⟫_ℝ *
          ⟪Φ.pairing.root i, Φ.pairing.root t⟫_ℝ := by
      conv_lhs => rw [← Φ.sum_inner_dual_smul_root b (Φ.pairing.root i), sum_inner]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [real_inner_smul_left, Φ.sum_inner_dual_smul_root b,
        real_inner_comm (Φ.pairing.root i) (Φ.pairing.root t)]
    have hle : ⟪Φ.pairing.root i, Φ.pairing.root i⟫_ℝ ≤ 0 := by
      rw [hsum]
      refine Finset.sum_nonpos fun t _ => mul_nonpos_of_nonneg_of_nonpos ?_ (hcon t)
      obtain ⟨n, hn⟩ := hnat t
      rw [Φ.inner_weight_eq b] at hn
      have h1 := Φ.root_normSq_pos (t : ι)
      have h2 : (0 : ℝ) ≤ n * ‖Φ.pairing.root i‖ ^ 2 := by positivity
      by_contra hcon2
      nlinarith [not_le.mp hcon2]
    rw [real_inner_self_eq_norm_sq] at hle
    linarith
  obtain ⟨n, hn⟩ := hnat s
  have hn1 : 1 ≤ n := by
    by_contra h
    have h0 : n = 0 := by omega
    rw [h0] at hn; push_cast at hn; linarith
  by_cases hti : (t : ι) = i
  · -- the long root is itself simple
    have h1 := Φ.inner_weight_root b s t
    rw [hti] at h1
    by_cases hts : t = s
    · subst hts
      rw [if_pos rfl, hti] at h1
      linarith
    · rw [if_neg hts] at h1
      linarith
  · -- reflect it, which lowers the height
    obtain ⟨l, hl, hnorm⟩ := Φ.exists_reflect (t : ι) i
    have hll := hlongEq hi hnorm
    have hht : ⟪Φ.pairing.root l, Φ.weylHeightVector b⟫_ℝ <
        ⟪Φ.pairing.root i, Φ.weylHeightVector b⟫_ℝ := by
      have := Φ.simpleReflection_decreases_weylHeight b t (Φ.pairing.root i) ht
      rwa [Φ.pairing.reflection_apply_root, ← hl] at this
    have hnot : ⟪Φ.pairing.root l, Φ.fundamentalWeight b s⟫_ℝ ≤ 0 := by
      by_contra hcon
      have := hmin l (by simpa [F] using ⟨hll, not_le.mp hcon⟩)
      linarith
    obtain ⟨m, hm, h3⟩ := Φ.exists_int_two_inner i (t : ι)
    have h2 := Φ.two_inner_le_of_isLong hi hti
    rw [real_inner_comm] at h2
    rw [hl, inner_sub_left, real_inner_smul_left, ← hm, Φ.inner_weight_root b s t] at hnot
    have hkey : 2 * ⟪Φ.pairing.root i, Φ.fundamentalWeight b s⟫_ℝ ≤ ‖Φ.pairing.root i‖ ^ 2 := by
      by_cases hts : t = s
      · subst hts
        rw [if_pos rfl] at hnot
        linarith
      · rw [if_neg hts] at hnot
        linarith
    have : (n : ℝ) ≤ 1 := by
      rw [hn] at hkey
      by_contra hcon
      nlinarith [not_le.mp hcon]
    have hn2 : n = 1 := by
      have : n ≤ 1 := by exact_mod_cast this
      omega
    rw [hn, hn2]; simp

theorem weight_norm_ne_zero [Nonempty ι] (s : b.support) : ‖Φ.fundamentalWeight b s‖ ≠ 0 :=
  fun h => by have := Φ.weight_normSq_pos b s; simp [h] at this

/-! ## The slice perpendicular to a fundamental weight -/

/-- The slice spanned by all simple roots except `α_s` consists of the vectors
perpendicular to `ω_s`. -/
theorem mem_deletedSubspace_iff [Nonempty ι] (s : b.support) (x : E) :
    x ∈ Φ.deletedSubspace b s ↔ ⟪x, Φ.fundamentalWeight b s⟫_ℝ = 0 := by
  constructor
  · intro hx
    unfold EuclideanRootSystem.deletedSubspace at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨t, rfl⟩ := hx
      rw [Φ.inner_weight_root b s t, if_neg t.property]
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [real_inner_smul_left, hx, mul_zero]
  · intro hx
    rw [Φ.inner_weight_eq b] at hx
    have hx' := (mul_eq_zero.mp hx).resolve_left
      (by linarith [Φ.root_normSq_pos (s : ι)] : ‖Φ.pairing.root (s : ι)‖ ^ 2 / 2 ≠ 0)
    rw [← Φ.sum_inner_dual_smul_root b x]
    refine Submodule.sum_mem _ fun t _ => ?_
    by_cases hts : t = s
    · rw [hts, hx', zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨t, hts⟩, rfl⟩)

omit [Fintype ι] [FiniteDimensional ℝ E] [DecidableEq ι] in
theorem isRootSpanned_deletedSubspace (s : b.support) :
    Φ.IsRootSpanned (Φ.deletedSubspace b s) := by
  have : Φ.deletedSubspace b s = Submodule.span ℝ (Φ.pairing.root ''
      (Set.range fun t : Φ.deletedIndex b s => ((t : b.support) : ι))) := by
    unfold EuclideanRootSystem.deletedSubspace
    rw [← Set.range_comp]; rfl
  rw [this]
  exact Φ.isRootSpanned_span _

/-- The projection onto that slice: `|πx|² = |x|² - (x, ω_s)² / |ω_s|²`. -/
theorem normSq_projection_deleted [Nonempty ι] (s : b.support) (x : E) :
    ‖(Φ.deletedSubspace b s).orthogonalProjectionOnto x‖ ^ 2 =
      ‖x‖ ^ 2 - ⟪x, Φ.fundamentalWeight b s⟫_ℝ ^ 2 / ‖Φ.fundamentalWeight b s‖ ^ 2 := by
  have hw := Φ.weight_normSq_pos b s
  have hw1 := Φ.weight_norm_ne_zero b s
  set w := Φ.fundamentalWeight b s with hwdef
  set c := ⟪x, w⟫_ℝ / ‖w‖ ^ 2 with hc
  have hmem : x - c • w ∈ Φ.deletedSubspace b s := by
    rw [Φ.mem_deletedSubspace_iff b s, ← hwdef, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hc]
    field_simp; ring
  have hproj : (Φ.deletedSubspace b s).starProjection x = x - c • w := by
    refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun y hy => ?_)
    have h0 := (Φ.mem_deletedSubspace_iff b s y).mp hy
    rw [← hwdef] at h0
    rw [sub_sub_cancel, real_inner_smul_left, real_inner_comm, h0, mul_zero]
  have h1 : ‖(Φ.deletedSubspace b s).orthogonalProjectionOnto x‖ =
      ‖(Φ.deletedSubspace b s).starProjection x‖ := rfl
  rw [h1, hproj, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, hc]
  field_simp; ring

/-- **The factor of a slice that misses one simple root.** -/
theorem kappaSlice_deletedSubspace [Nonempty ι] [Φ.pairing.IsIrreducible] {i : ι}
    (hi : Φ.IsLong i) (s : b.support) (hU : Φ.deletedSubspace b s ≠ ⊥) :
    Φ.kappaSlice (Φ.deletedSubspace b s) (Φ.isRootSpanned_deletedSubspace b s) =
      max 1 (2 - ‖Φ.pairing.root i‖ ^ 2 / (2 * ‖Φ.fundamentalWeight b s‖ ^ 2)) := by
  have hlen : ∀ {j : ι}, Φ.IsLong j → ‖Φ.pairing.root j‖ = ‖Φ.pairing.root i‖ :=
    fun hj => le_antisymm (hi _) (hj _)
  have hi0 := Φ.root_normSq_pos i
  have hw := Φ.weight_normSq_pos b s
  have hw1 := Φ.weight_norm_ne_zero b s
  have hi1 : ‖Φ.pairing.root i‖ ≠ 0 := fun h => by simp [h] at hi0
  obtain ⟨hmem, hup⟩ := (Φ.kappaSlice_isGreatest _ (Φ.isRootSpanned_deletedSubspace b s) hU).1
  have hval : ∀ j, Φ.IsLong j → 2 - 2 * Metric.infDist (Φ.pairing.root j)
      (Φ.deletedSubspace b s) ^ 2 / ‖Φ.pairing.root j‖ ^ 2 =
      2 - (2 * ⟪Φ.pairing.root j, Φ.fundamentalWeight b s⟫_ℝ) ^ 2 /
        (2 * ‖Φ.fundamentalWeight b s‖ ^ 2 * ‖Φ.pairing.root i‖ ^ 2) := by
    intro j hj
    rw [Φ.candidate_eq, Φ.normSq_projection_deleted b s, hlen hj]
    field_simp
  apply le_antisymm
  · rcases hmem with h1 | ⟨j, hj, hjU, h1⟩
    · rw [h1]; exact le_max_left _ _
    · rw [h1, hval j hj]
      refine le_trans ?_ (le_max_right _ _)
      have hc : (‖Φ.pairing.root i‖ ^ 2) ^ 2 ≤
          (2 * ⟪Φ.pairing.root j, Φ.fundamentalWeight b s⟫_ℝ) ^ 2 := by
        have hne : ⟪Φ.pairing.root j, Φ.fundamentalWeight b s⟫_ℝ ≠ 0 :=
          fun h0 => hjU ((Φ.mem_deletedSubspace_iff b s _).mpr h0)
        have hint : ∃ n : ℕ, (2 * ⟪Φ.pairing.root j, Φ.fundamentalWeight b s⟫_ℝ) ^ 2 =
            (n * ‖Φ.pairing.root i‖ ^ 2) ^ 2 := by
          rcases Φ.weight_coordinates b j with hco | hco
          · obtain ⟨n, hn⟩ := hco s
            exact ⟨n, by rw [hn, hlen hj]⟩
          · obtain ⟨n, hn⟩ := hco s
            exact ⟨n, by rw [hn, hlen hj]; ring⟩
        obtain ⟨n, hn⟩ := hint
        have hn1 : (1 : ℝ) ≤ n := by
          have : 1 ≤ n := by
            by_contra h0
            have h0' : n = 0 := by omega
            rw [h0'] at hn
            push_cast at hn
            apply hne
            nlinarith
          exact_mod_cast this
        rw [hn]
        exact pow_le_pow_left₀ hi0.le (by nlinarith) 2
      have hd : 0 < 2 * ‖Φ.fundamentalWeight b s‖ ^ 2 * ‖Φ.pairing.root i‖ ^ 2 := by positivity
      have h2 := div_le_div_of_nonneg_right hc hd.le
      have h3 : (‖Φ.pairing.root i‖ ^ 2) ^ 2 /
          (2 * ‖Φ.fundamentalWeight b s‖ ^ 2 * ‖Φ.pairing.root i‖ ^ 2) =
          ‖Φ.pairing.root i‖ ^ 2 / (2 * ‖Φ.fundamentalWeight b s‖ ^ 2) := by field_simp
      rw [h3] at h2
      linarith
  · refine max_le (hup (Or.inl rfl)) ?_
    obtain ⟨j, hj, hcoord⟩ := Φ.exists_isLong_coordinate_one b s
    have hjU : Φ.pairing.root j ∉ Φ.deletedSubspace b s := by
      rw [Φ.mem_deletedSubspace_iff b s]
      have := Φ.root_normSq_pos j
      intro h0; rw [h0] at hcoord; linarith
    have h1 := hup (Or.inr ⟨j, hj, hjU, rfl⟩)
    rw [hval j hj, hcoord, hlen hj] at h1
    have h3 : (‖Φ.pairing.root i‖ ^ 2) ^ 2 /
          (2 * ‖Φ.fundamentalWeight b s‖ ^ 2 * ‖Φ.pairing.root i‖ ^ 2) =
          ‖Φ.pairing.root i‖ ^ 2 / (2 * ‖Φ.fundamentalWeight b s‖ ^ 2) := by field_simp
    rw [h3] at h1
    exact h1

/-! ## Every slice is at least as far away as one of these -/

/-- If a long root `α` lies outside a slice `U`, then for some fundamental weight
`dist(α, U)² ≥ (|α|² / 2)² / |ω_s|²`. -/
theorem exists_weight_le_infDist [Nonempty ι] (U : Submodule ℝ E) (h : Φ.IsRootSpanned U)
    {i : ι} (_hi : Φ.IsLong i) (hiU : Φ.pairing.root i ∉ U) :
    ∃ s : b.support, (‖Φ.pairing.root i‖ ^ 2 / 2) ^ 2 / ‖Φ.fundamentalWeight b s‖ ^ 2 ≤
      Metric.infDist (Φ.pairing.root i) U ^ 2 := by
  classical
  set α := Φ.pairing.root i with hα
  let sp : Finset ι → Submodule ℝ E := fun A => Submodule.span ℝ (Φ.pairing.root '' (A : Set ι))
  -- a largest set of roots that contains the roots of `U` and does not span `α`
  let F : Finset (Finset ι) := Finset.univ.filter fun A => U ≤ sp A ∧ α ∉ sp A
  have hF : F.Nonempty := by
    refine ⟨Finset.univ.filter fun j => Φ.pairing.root j ∈ U, ?_⟩
    have hsp : sp (Finset.univ.filter fun j => Φ.pairing.root j ∈ U) = U := by
      have := (Φ.isRootSpanned_iff U).mp h
      simpa [sp] using this
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hsp]
    exact ⟨le_rfl, hiU⟩
  obtain ⟨A, hAF, hmax⟩ := F.exists_max_image Finset.card hF
  obtain ⟨hUA, hαA⟩ : U ≤ sp A ∧ α ∉ sp A := by simpa [F] using hAF
  set H := sp A with hH
  -- together with `α` it spans everything
  have hroot : ∀ j, ∃ y ∈ H, ∃ c : ℝ, Φ.pairing.root j = y + c • α := by
    intro j
    by_cases hj : j ∈ A
    · exact ⟨_, Submodule.subset_span ⟨j, hj, rfl⟩, 0, by simp⟩
    · have hins : sp (insert j A) = Submodule.span ℝ (insert (Φ.pairing.root j)
          (Φ.pairing.root '' (A : Set ι))) := by
        simp only [sp, Finset.coe_insert, Set.image_insert_eq]
      have hle : H ≤ sp (insert j A) := Submodule.span_mono
        (Set.image_mono (by exact_mod_cast Finset.subset_insert j A))
      have hα' : α ∈ sp (insert j A) := by
        by_contra hcon
        have hc := hmax (insert j A) (by simpa [F] using ⟨hUA.trans hle, hcon⟩)
        rw [Finset.card_insert_of_notMem hj] at hc
        omega
      rw [hins, Submodule.mem_span_insert] at hα'
      obtain ⟨a, z, hz, haz⟩ := hα'
      have ha : a ≠ 0 := by
        rintro rfl
        rw [zero_smul, zero_add] at haz
        exact hαA (haz ▸ hz)
      refine ⟨-(a⁻¹ • z), Submodule.neg_mem _ (Submodule.smul_mem _ _ hz), a⁻¹, ?_⟩
      rw [haz, smul_add, smul_smul, inv_mul_cancel₀ ha, one_smul]
      abel
  have hall : ∀ x : E, ∃ y ∈ H, ∃ c : ℝ, x = y + c • α := by
    intro x
    rw [← Φ.sum_inner_dual_smul_root b x]
    refine Finset.sum_induction _ (fun x => ∃ y ∈ H, ∃ c : ℝ, x = y + c • α) ?_ ?_ ?_
    · rintro _ _ ⟨y, hy, c, rfl⟩ ⟨y', hy', c', rfl⟩
      exact ⟨y + y', Submodule.add_mem _ hy hy', c + c', by rw [add_smul]; abel⟩
    · exact ⟨0, Submodule.zero_mem _, 0, by simp⟩
    · intro t _
      obtain ⟨y, hy, c, hc⟩ := hroot t
      refine ⟨⟪x, Φ.simpleRootDualBasis b t⟫_ℝ • y, Submodule.smul_mem _ _ hy,
        ⟪x, Φ.simpleRootDualBasis b t⟫_ℝ * c, ?_⟩
      rw [hc, smul_add, smul_smul]
  -- the perpendicular from `α` to `H`
  set v := α - H.starProjection α with hv
  have hvperp : ∀ y ∈ H, ⟪y, v⟫_ℝ = 0 := fun y hy =>
    (H.mem_orthogonal v).mp (H.sub_starProjection_mem_orthogonal α) y hy
  have hvH : H.starProjection α ∈ H := by
    rw [H.starProjection_apply]; exact Submodule.coe_mem _
  have hv0 : v ≠ 0 := fun h0 => hαA (by rw [sub_eq_zero.mp h0]; exact hvH)
  have hαv : ⟪α, v⟫_ℝ = ‖v‖ ^ 2 := by
    have : α = H.starProjection α + v := by rw [hv]; abel
    conv_lhs => rw [this]
    rw [inner_add_left, hvperp _ hvH, zero_add, real_inner_self_eq_norm_sq]
  have hvpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
  have hmemH : ∀ x : E, ⟪x, v⟫_ℝ = 0 → x ∈ H := by
    intro x hx
    obtain ⟨y, hy, c, rfl⟩ := hall x
    rw [inner_add_left, hvperp y hy, real_inner_smul_left, hαv, zero_add] at hx
    rcases mul_eq_zero.mp hx with hc | hc
    · rw [hc, zero_smul, add_zero]; exact hy
    · exact absurd hc hvpos.ne'
  have hdist : ‖v‖ ^ 2 ≤ Metric.infDist α U ^ 2 := by
    have h1 : Metric.infDist α H ≤ Metric.infDist α U :=
      Metric.infDist_le_infDist_of_subset hUA ⟨0, Submodule.zero_mem _⟩
    have h2 := normSq_projection_eq H α
    have h3 : ‖H.orthogonalProjectionOnto α‖ ^ 2 = ‖α‖ ^ 2 - ‖v‖ ^ 2 := by
      have h4 := H.norm_sq_eq_add_norm_sq_starProjection α
      have h5 : Hᗮ.starProjection α = v := H.starProjection_orthogonal_val α
      rw [h5] at h4
      have h6 : ‖H.orthogonalProjectionOnto α‖ = ‖H.starProjection α‖ := rfl
      rw [h6]
      simp only [pow_two] at h4 ⊢
      linarith
    have h7 : ‖v‖ ^ 2 = Metric.infDist α H ^ 2 := by linarith
    rw [h7]
    exact pow_le_pow_left₀ Metric.infDist_nonneg h1 2
  -- move `v` into the (negative) Weyl chamber
  obtain ⟨g, hg⟩ := Φ.exists_weyl_antidominant b v
  set u := Φ.pairing.weylGroupRootRep g v with hu
  have hgroot : ∀ j, ∃ j', Φ.pairing.root j' = Φ.pairing.weylGroupRootRep g (Φ.pairing.root j) := by
    intro j
    obtain ⟨j', hj'⟩ := Φ.weylGroupRootRep_root_mem_rootSet g j
    exact ⟨j', hj'⟩
  have hunorm : ‖u‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    exact Φ.weylGroupRootRep_inner g v v
  have hu0 : u ≠ 0 := fun h0 => by 
    rw [h0, norm_zero, zero_pow two_ne_zero] at hunorm
    exact hv0 (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hunorm.symm))
  obtain ⟨s, hs⟩ : ∃ s : b.support, ⟪u, Φ.pairing.root s⟫_ℝ ≠ 0 := by
    by_contra! hcon
    apply hu0
    rw [← Φ.sum_inner_root_smul_dual b u]
    exact Finset.sum_eq_zero fun t _ => by rw [hcon t, zero_smul]
  have hsneg : ⟪u, Φ.pairing.root s⟫_ℝ < 0 := lt_of_le_of_ne (hg s) hs
  -- roots perpendicular to `u` are perpendicular to `ω_s`
  have hperpRoot : ∀ j, ⟪Φ.pairing.root j, u⟫_ℝ = 0 →
      ⟪Φ.pairing.root j, Φ.fundamentalWeight b s⟫_ℝ = 0 := by
    intro j hj
    have hsum : ∑ t : b.support, ⟪Φ.pairing.root j, Φ.simpleRootDualBasis b t⟫_ℝ *
        ⟪u, Φ.pairing.root t⟫_ℝ = 0 := by
      rw [← hj]
      conv_rhs => rw [← Φ.sum_inner_dual_smul_root b (Φ.pairing.root j), sum_inner]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [real_inner_smul_left, real_inner_comm u]
    have hj0 := Φ.root_normSq_pos j
    rcases Φ.weight_coordinates b j with hco | hco
    · have hnn : ∀ t : b.support, 0 ≤ ⟪Φ.pairing.root j, Φ.simpleRootDualBasis b t⟫_ℝ := by
        intro t
        obtain ⟨n, hn⟩ := hco t
        rw [Φ.inner_weight_eq b] at hn
        have h1 := Φ.root_normSq_pos (t : ι)
        have h2 : (0 : ℝ) ≤ n * ‖Φ.pairing.root j‖ ^ 2 := by positivity
        by_contra hcon
        nlinarith [not_le.mp hcon]
      have := (Finset.sum_eq_zero_iff_of_nonpos fun t _ =>
        mul_nonpos_of_nonneg_of_nonpos (hnn t) (hg t)).mp hsum s (Finset.mem_univ _)
      rw [Φ.inner_weight_eq b, (mul_eq_zero.mp this).resolve_right hs, mul_zero]
    · have hnp : ∀ t : b.support, ⟪Φ.pairing.root j, Φ.simpleRootDualBasis b t⟫_ℝ ≤ 0 := by
        intro t
        obtain ⟨n, hn⟩ := hco t
        rw [Φ.inner_weight_eq b] at hn
        have h1 := Φ.root_normSq_pos (t : ι)
        have h2 : (0 : ℝ) ≤ n * ‖Φ.pairing.root j‖ ^ 2 := by positivity
        by_contra hcon
        nlinarith [not_le.mp hcon]
      have := (Finset.sum_eq_zero_iff_of_nonneg fun t _ =>
        mul_nonneg_of_nonpos_of_nonpos (hnp t) (hg t)).mp hsum s (Finset.mem_univ _)
      rw [Φ.inner_weight_eq b, (mul_eq_zero.mp this).resolve_right hs, mul_zero]
  have hperp : ∀ x : E, ⟪x, u⟫_ℝ = 0 → ⟪x, Φ.fundamentalWeight b s⟫_ℝ = 0 := by
    intro x hx
    have hx1 : Φ.pairing.weylGroupRootRep g (Φ.pairing.weylGroupRootRep g⁻¹ x) = x := by
      simp
    have hx2 : Φ.pairing.weylGroupRootRep g⁻¹ x ∈ H := by
      apply hmemH
      rw [← Φ.weylGroupRootRep_inner g, hx1]
      exact hx
    have hgen : ∀ y ∈ H, ⟪Φ.pairing.weylGroupRootRep g y, Φ.fundamentalWeight b s⟫_ℝ = 0 := by
      intro y hy
      have hy' : y ∈ Submodule.span ℝ (Φ.pairing.root '' (A : Set ι)) := hy
      induction hy' using Submodule.span_induction with
      | mem y hyA =>
        obtain ⟨j, hj, rfl⟩ := hyA
        obtain ⟨j', hj'⟩ := hgroot j
        rw [← hj']
        apply hperpRoot
        rw [hj', hu, Φ.weylGroupRootRep_inner g]
        exact hvperp _ (Submodule.subset_span ⟨j, hj, rfl⟩)
      | zero => simp
      | add y z hy1 hz1 hy2 hz2 =>
        rw [map_add, inner_add_left, hy2 hy1, hz2 hz1, add_zero]
      | smul c y hy1 hy2 => rw [map_smul, real_inner_smul_left, hy2 hy1, mul_zero]
    rw [← hx1]
    exact hgen _ hx2
  -- so `u` is a multiple of `ω_s`
  have hzero : ∀ t : b.support, t ≠ s → ⟪u, Φ.pairing.root t⟫_ℝ = 0 := by
    intro t hts
    have h1 := hperp (⟪u, Φ.pairing.root t⟫_ℝ • Φ.pairing.root s -
      ⟪u, Φ.pairing.root s⟫_ℝ • Φ.pairing.root t) (by
        rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_comm u (Φ.pairing.root s), real_inner_comm u (Φ.pairing.root t)]
        ring)
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, Φ.inner_weight_root b s s,
      Φ.inner_weight_root b s t, if_pos rfl, if_neg hts, mul_zero, sub_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_right (by linarith [Φ.root_normSq_pos (s : ι)])
  obtain ⟨c, hc⟩ : ∃ c : ℝ, u = c • Φ.fundamentalWeight b s := by
    refine ⟨⟪u, Φ.pairing.root s⟫_ℝ / (‖Φ.pairing.root (s : ι)‖ ^ 2 / 2), ?_⟩
    have h1 := Φ.sum_inner_root_smul_dual b u
    rw [Finset.sum_eq_single s (fun t _ hts => by rw [hzero t hts, zero_smul])
      (fun h0 => absurd (Finset.mem_univ _) h0)] at h1
    have h2 := Φ.root_normSq_pos (s : ι)
    conv_lhs => rw [← h1]
    unfold EuclideanRootSystem.fundamentalWeight EuclideanRootSystem.rootLengthHalf
    rw [smul_smul, div_mul_cancel₀ _ (by linarith : ‖Φ.pairing.root (s : ι)‖ ^ 2 / 2 ≠ 0)]
  refine ⟨s, le_trans ?_ hdist⟩
  -- the long root `gα` has a nonzero integer coordinate
  obtain ⟨i', hi'⟩ := hgroot i
  have hw := Φ.weight_normSq_pos b s
  set W := ‖Φ.fundamentalWeight b s‖ ^ 2 with hW
  set a := ⟪Φ.pairing.root i', Φ.fundamentalWeight b s⟫_ℝ with ha
  have h1 : c * a = ‖v‖ ^ 2 := by
    rw [← hαv, ← Φ.weylGroupRootRep_inner g, ← hi', ← hu, hc, real_inner_smul_right]
  have h2 : c ^ 2 * W = ‖v‖ ^ 2 := by
    rw [← hunorm, hc, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hnormi : ‖Φ.pairing.root i'‖ ^ 2 = ‖α‖ ^ 2 := by
    rw [hi', ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    exact Φ.weylGroupRootRep_inner g _ _
  have hα0 : 0 < ‖α‖ ^ 2 := Φ.root_normSq_pos i
  have ha2 : (‖α‖ ^ 2 / 2) ^ 2 ≤ a ^ 2 := by
    have hane : a ≠ 0 := by
      intro h0; rw [h0, mul_zero] at h1; linarith
    have hint : ∃ n : ℕ, (2 * a) ^ 2 = (n * ‖α‖ ^ 2) ^ 2 := by
      rcases Φ.weight_coordinates b i' with hco | hco
      · obtain ⟨n, hn⟩ := hco s
        exact ⟨n, by rw [ha, hn, hnormi]⟩
      · obtain ⟨n, hn⟩ := hco s
        exact ⟨n, by rw [ha, hn, hnormi]; ring⟩
    obtain ⟨n, hn⟩ := hint
    have hn1 : (1 : ℝ) ≤ n := by
      have : 1 ≤ n := by
        by_contra h0
        have h0' : n = 0 := by omega
        rw [h0'] at hn
        push_cast at hn
        apply hane
        nlinarith
      exact_mod_cast this
    have : (‖α‖ ^ 2) ^ 2 ≤ (n * ‖α‖ ^ 2) ^ 2 :=
      pow_le_pow_left₀ hα0.le (by nlinarith) 2
    nlinarith
  have hcne : c ≠ 0 := by rintro rfl; rw [zero_mul] at h1; linarith
  have h3 : a = c * W := mul_left_cancel₀ hcne (by rw [h1, ← h2]; ring)
  rw [div_le_iff₀ hw]
  calc (‖α‖ ^ 2 / 2) ^ 2 ≤ a ^ 2 := ha2
    _ = ‖v‖ ^ 2 * W := by rw [← h2, h3]; ring

/-! ## The factor of the root system -/

/-- **The factor of the root system.** Let `α` be a long root.  `κ(Φ)` is the largest of `1` and
the numbers `2 - |α|² / (2 |ω_s|²)`, and it is attained by a slice. -/
theorem kappa_isGreatest_weights [Nonempty ι] [Φ.pairing.IsIrreducible] {i : ι}
    (hi : Φ.IsLong i) :
    IsGreatest ({1} ∪ Set.range fun s : b.support =>
      2 - ‖Φ.pairing.root i‖ ^ 2 / (2 * ‖Φ.fundamentalWeight b s‖ ^ 2)) Φ.kappa ∧
    IsGreatest Φ.sliceValues Φ.kappa := by
  have hlen : ∀ {j : ι}, Φ.IsLong j → ‖Φ.pairing.root j‖ = ‖Φ.pairing.root i‖ :=
    fun hj => le_antisymm (hi _) (hj _)
  have hi0 := Φ.root_normSq_pos i
  set T : Set ℝ := {1} ∪ Set.range fun s : b.support =>
      2 - ‖Φ.pairing.root i‖ ^ 2 / (2 * ‖Φ.fundamentalWeight b s‖ ^ 2) with hT
  have hfin : T.Finite := (Set.finite_singleton _).union (Set.finite_range _)
  obtain ⟨M, hM, hmax⟩ := hfin.exists_maximalFor id _ ⟨1, Or.inl rfl⟩
  have hup : ∀ x ∈ T, x ≤ M := fun x hx => by
    rcases le_total x M with h' | h'
    · exact h'
    · exact hmax hx h'
  have h1 : 1 ≤ M := hup 1 (Or.inl rfl)
  -- no slice has a larger factor
  have hupper : ∀ x ∈ Φ.sliceValues, x ≤ M := by
    rintro _ ⟨U, h, hU, rfl⟩
    rcases (Φ.kappaSlice_isGreatest U h hU).1.1 with hk | ⟨j, hj, hjU, hk⟩
    · rw [hk]; exact h1
    · rw [hk]
      obtain ⟨s, hs⟩ := Φ.exists_weight_le_infDist b U h hj hjU
      refine le_trans ?_ (hup _ (Or.inr ⟨s, rfl⟩))
      have hw := Φ.weight_normSq_pos b s
      rw [hlen hj] at hs ⊢
      have : ‖Φ.pairing.root i‖ ^ 2 / (2 * ‖Φ.fundamentalWeight b s‖ ^ 2) =
          2 * ((‖Φ.pairing.root i‖ ^ 2 / 2) ^ 2 / ‖Φ.fundamentalWeight b s‖ ^ 2) /
            ‖Φ.pairing.root i‖ ^ 2 := by
        field_simp
      change _ ≤ 2 - ‖Φ.pairing.root i‖ ^ 2 / (2 * ‖Φ.fundamentalWeight b s‖ ^ 2)
      rw [this]
      have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs zero_le_two) hi0.le
      linarith
  -- the largest candidate is the factor of a slice
  have hmem : M ∈ Φ.sliceValues := by
    rcases hM with hM1 | ⟨s, hs⟩
    · have htop : Φ.IsRootSpanned ⊤ := by
        rw [Φ.isRootSpanned_iff, eq_top_iff]
        intro x _
        rw [← Φ.sum_inner_dual_smul_root b x]
        exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _
          (Submodule.subset_span ⟨(t : ι), show Φ.pairing.root t ∈ (⊤ : Submodule ℝ E) from Submodule.mem_top, rfl⟩)
      have hne : (⊤ : Submodule ℝ E) ≠ ⊥ := by
        intro h0
        have : Φ.pairing.root i ∈ (⊥ : Submodule ℝ E) := h0 ▸ Submodule.mem_top
        rw [Submodule.mem_bot] at this
        rw [this] at hi0; simp at hi0
      refine ⟨⊤, htop, hne, ?_⟩
      rcases (Φ.kappaSlice_isGreatest ⊤ htop hne).1.1 with hk | ⟨j, -, hj, -⟩
      · rw [hk]; exact hM1
      · exact absurd Submodule.mem_top hj
    · obtain ⟨j, hj, hcoord⟩ := Φ.exists_isLong_coordinate_one b s
      have hspan := Φ.isRootSpanned_deletedSubspace b s
      have hw := Φ.weight_normSq_pos b s
      have hval : 2 * ‖(Φ.deletedSubspace b s).orthogonalProjectionOnto (Φ.pairing.root j)‖ ^ 2 /
          ‖Φ.pairing.root j‖ ^ 2 = M := by
        have hc : ⟪Φ.pairing.root j, Φ.fundamentalWeight b s⟫_ℝ =
            ‖Φ.pairing.root j‖ ^ 2 / 2 := by linarith
        have hw1 := Φ.weight_norm_ne_zero b s
        have hi1 : ‖Φ.pairing.root i‖ ≠ 0 := fun h => by simp [h] at hi0
        rw [← hs, Φ.normSq_projection_deleted b s, hc, hlen hj]
        field_simp
      have hjU : Φ.pairing.root j ∉ Φ.deletedSubspace b s := by
        rw [Φ.mem_deletedSubspace_iff b s]
        have := Φ.root_normSq_pos j
        intro h0; rw [h0] at hcoord; linarith
      have hne : Φ.deletedSubspace b s ≠ ⊥ := by
        intro h0
        have hz : (Φ.deletedSubspace b s).orthogonalProjectionOnto (Φ.pairing.root j) = 0 := by
          apply Subtype.ext
          exact (Submodule.mem_bot ℝ).mp (h0.le ((Φ.deletedSubspace b s).orthogonalProjectionOnto
            (Φ.pairing.root j)).property)
        rw [hz] at hval
        simp at hval
        linarith
      refine ⟨_, hspan, hne, le_antisymm ?_ (hupper _ ⟨_, hspan, hne, rfl⟩)⟩
      rw [← hval, ← Φ.candidate_eq]
      exact (Φ.kappaSlice_isGreatest _ hspan hne).1.2 (Or.inr ⟨j, hj, hjU, rfl⟩)
  have hk : Φ.kappa = M := IsGreatest.csSup_eq ⟨hmem, hupper⟩
  rw [hk]
  exact ⟨⟨hM, hup⟩, hmem, hupper⟩

end EuclideanRootSystem

end RootPolytopeProjections
