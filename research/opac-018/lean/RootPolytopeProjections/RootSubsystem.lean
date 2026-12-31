import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.RootSystem.Basic
import Mathlib.LinearAlgebra.RootSystem.BaseExists
import Mathlib.LinearAlgebra.RootSystem.OfBilinear
import RootPolytopeProjections.EuclideanBasis

/-!
# The root subsystem on a root-spanned Euclidean subspace

For a subspace `U`, the roots of `Phi` lying in `U` are restricted to the
literal subtype carrier.  No replacement root set or conditional theorem is
introduced.
-/

namespace RootPolytopeProjections

open Module Set Submodule
open scoped InnerProductSpace

variable {ι E : Type*}
  [Fintype ι]
  [DecidableEq ι]
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable (Φ : EuclideanRootSystem ι E)

abbrev EuclideanRootSystem.subsystemIndex (U : Submodule ℝ E) :=
  {i : ι // Φ.pairing.root i ∈ U}

noncomputable def EuclideanRootSystem.subsystemRoot
    (U : Submodule ℝ E) : Φ.subsystemIndex U ↪ U where
  toFun i := ⟨Φ.pairing.root i, i.property⟩
  inj' := by
    intro i j hij
    apply Subtype.ext
    apply Φ.pairing.root.injective
    exact congrArg Subtype.val hij

def EuclideanRootSystem.IsRootSpanned (U : Submodule ℝ E) : Prop :=
  Submodule.span ℝ (Set.range (Φ.subsystemRoot U)) = ⊤

noncomputable def EuclideanRootSystem.subsystemCorootVector
    (U : Submodule ℝ E) (i : Φ.subsystemIndex U) : U :=
  (2 / ‖Φ.pairing.root i‖ ^ 2) • Φ.subsystemRoot U i

omit [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ E] in
theorem EuclideanRootSystem.inner_subsystemRoot_subsystemCorootVector
    (U : Submodule ℝ E) (i j : Φ.subsystemIndex U) :
    ⟪Φ.subsystemRoot U i, Φ.subsystemCorootVector U j⟫_ℝ =
      Φ.pairing.pairing i j := by
  have hroot := Φ.innerInvariantForm.two_mul_apply_root_root (i : ι) (j : ι)
  rw [Φ.innerInvariantForm_apply, Φ.innerInvariantForm_apply,
    real_inner_self_eq_norm_sq] at hroot
  have hnorm : ‖Φ.pairing.root j‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (Φ.pairing.ne_zero j))
  rw [EuclideanRootSystem.subsystemCorootVector, real_inner_smul_right]
  change (2 / ‖Φ.pairing.root j‖ ^ 2) *
      ⟪Φ.pairing.root i, Φ.pairing.root j⟫_ℝ = Φ.pairing.pairing i j
  rw [div_mul_eq_mul_div, div_eq_iff hnorm]
  exact hroot

noncomputable def EuclideanRootSystem.subsystemCoroot
    (U : Submodule ℝ E) : Φ.subsystemIndex U ↪ U where
  toFun := Φ.subsystemCorootVector U
  inj' := by
    intro i j hij
    letI : Φ.pairing.IsReduced := Φ.isReduced
    apply Subtype.ext
    apply (Φ.pairing.pairing_two_two_iff (i : ι) (j : ι)).mp
    constructor
    · calc
        Φ.pairing.pairing i j =
            ⟪Φ.subsystemRoot U i, Φ.subsystemCorootVector U j⟫_ℝ :=
          (Φ.inner_subsystemRoot_subsystemCorootVector U i j).symm
        _ = ⟪Φ.subsystemRoot U i, Φ.subsystemCorootVector U i⟫_ℝ := by
          rw [hij]
        _ = Φ.pairing.pairing i i :=
          Φ.inner_subsystemRoot_subsystemCorootVector U i i
        _ = 2 := Φ.pairing.pairing_same i
    · calc
        Φ.pairing.pairing j i =
            ⟪Φ.subsystemRoot U j, Φ.subsystemCorootVector U i⟫_ℝ :=
          (Φ.inner_subsystemRoot_subsystemCorootVector U j i).symm
        _ = ⟪Φ.subsystemRoot U j, Φ.subsystemCorootVector U j⟫_ℝ := by
          rw [hij]
        _ = Φ.pairing.pairing j j :=
          Φ.inner_subsystemRoot_subsystemCorootVector U j j
        _ = 2 := Φ.pairing.pairing_same j

noncomputable instance submoduleInnerBilinForm_isPerfPair
    (U : Submodule ℝ E) : (innerₗ U).IsPerfPair := by
  have hnondeg := innerBilinForm_nondegenerate (E := U)
  apply LinearMap.IsPerfPair.of_injective
  · intro x y hxy
    apply sub_eq_zero.mp
    apply hnondeg.1 (x - y)
    intro z
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    exact LinearMap.congr_fun hxy z
  · intro x y hxy
    apply sub_eq_zero.mp
    apply hnondeg.2 (x - y)
    intro z
    have h := LinearMap.congr_fun hxy z
    simpa only [LinearMap.flip_apply, map_sub, LinearMap.sub_apply,
      sub_eq_zero] using h

noncomputable def EuclideanRootSystem.rootSubsystemPairing
    (U : Submodule ℝ E) (hspan : Φ.IsRootSpanned U) :
    RootPairing (Φ.subsystemIndex U) ℝ U U := by
  let root := Φ.subsystemRoot U
  let coroot := Φ.subsystemCoroot U
  let p : U →ₗ[ℝ] U →ₗ[ℝ] ℝ := innerₗ U
  have hp (i : Φ.subsystemIndex U) : p (root i) (coroot i) = 2 := by
    change ⟪Φ.subsystemRoot U i, Φ.subsystemCorootVector U i⟫_ℝ = 2
    rw [Φ.inner_subsystemRoot_subsystemCorootVector U i i,
      Φ.pairing.pairing_same]
  have hs (i : Φ.subsystemIndex U) :
      MapsTo (preReflection (root i) (p.flip (coroot i)))
        (range root) (range root) := by
    rintro _ ⟨j, rfl⟩
    let k : Φ.subsystemIndex U :=
      ⟨Φ.pairing.reflectionPerm (i : ι) (j : ι), by
        rw [← Φ.pairing.reflectionPerm_root]
        exact U.sub_mem j.property (U.smul_mem _ i.property)⟩
    refine ⟨k, ?_⟩
    apply Subtype.ext
    change Φ.pairing.root (Φ.pairing.reflectionPerm i j) =
      Φ.pairing.root j -
        ⟪Φ.subsystemRoot U j, Φ.subsystemCorootVector U i⟫_ℝ •
          Φ.pairing.root i
    rw [Φ.inner_subsystemRoot_subsystemCorootVector U j i]
    exact (Φ.pairing.reflectionPerm_root i j).symm
  exact RootPairing.mk'' p root coroot hp hs hspan

omit [DecidableEq ι] in
@[simp]
theorem EuclideanRootSystem.rootSubsystemPairing_root
    (U : Submodule ℝ E) (hspan : Φ.IsRootSpanned U)
    (i : Φ.subsystemIndex U) :
    (Φ.rootSubsystemPairing U hspan).root i = Φ.subsystemRoot U i := by
  rfl

omit [DecidableEq ι] in
@[simp]
theorem EuclideanRootSystem.rootSubsystemPairing_coroot
    (U : Submodule ℝ E) (hspan : Φ.IsRootSpanned U)
    (i : Φ.subsystemIndex U) :
    (Φ.rootSubsystemPairing U hspan).coroot i =
      Φ.subsystemCorootVector U i := by
  rfl

omit [DecidableEq ι] in
@[simp]
theorem EuclideanRootSystem.rootSubsystemPairing_pairing
    (U : Submodule ℝ E) (hspan : Φ.IsRootSpanned U)
    (i j : Φ.subsystemIndex U) :
    (Φ.rootSubsystemPairing U hspan).pairing i j =
      Φ.pairing.pairing i j := by
  change ⟪Φ.subsystemRoot U i, Φ.subsystemCorootVector U j⟫_ℝ =
    Φ.pairing.pairing i j
  exact Φ.inner_subsystemRoot_subsystemCorootVector U i j

instance EuclideanRootSystem.rootSubsystemPairing_isRootSystem
    (U : Submodule ℝ E) (hspan : Φ.IsRootSpanned U) :
    (Φ.rootSubsystemPairing U hspan).IsRootSystem := by
  unfold EuclideanRootSystem.rootSubsystemPairing
  apply RootPairing.isRootSystem_mk''
  intro i j
  letI : Φ.pairing.IsCrystallographic := Φ.isCrystallographic
  refine ⟨Φ.pairing.pairingIn ℤ (i : ι) (j : ι), ?_⟩
  change (Φ.pairing.pairingIn ℤ (i : ι) (j : ι) : ℝ) =
    ⟪Φ.subsystemRoot U i, Φ.subsystemCorootVector U j⟫_ℝ
  rw [Φ.inner_subsystemRoot_subsystemCorootVector U i j]
  simpa using Φ.pairing.algebraMap_pairingIn (S := ℤ) (i : ι) (j : ι)

instance EuclideanRootSystem.rootSubsystemPairing_isCrystallographic
    (U : Submodule ℝ E) (hspan : Φ.IsRootSpanned U) :
    (Φ.rootSubsystemPairing U hspan).IsCrystallographic where
  exists_value i j := by
    letI : Φ.pairing.IsCrystallographic := Φ.isCrystallographic
    refine ⟨Φ.pairing.pairingIn ℤ (i : ι) (j : ι), ?_⟩
    rw [Φ.rootSubsystemPairing_pairing U hspan]
    simpa using Φ.pairing.algebraMap_pairingIn (S := ℤ) (i : ι) (j : ι)

instance EuclideanRootSystem.rootSubsystemPairing_isReduced
    (U : Submodule ℝ E) (hspan : Φ.IsRootSpanned U) :
    (Φ.rootSubsystemPairing U hspan).IsReduced where
  eq_or_eq_neg i j hdep := by
    letI : Φ.pairing.IsReduced := Φ.isReduced
    have hdepAmbient : ¬ LinearIndependent ℝ
        ![Φ.pairing.root (i : ι), Φ.pairing.root (j : ι)] := by
      intro hambient
      apply hdep
      have hsub : LinearIndependent ℝ
          ![Φ.subsystemRoot U i, Φ.subsystemRoot U j] := by
        refine (LinearIndependent.pair_iff' ?_).2 ?_
        · intro hzero
          apply Φ.pairing.ne_zero (i : ι)
          exact congrArg Subtype.val hzero
        · intro a hsmul
          have hamb := (LinearIndependent.pair_iff'
            (Φ.pairing.ne_zero (i : ι))).1 hambient a
          apply hamb
          exact congrArg Subtype.val hsmul
      simpa only [Φ.rootSubsystemPairing_root U hspan] using hsub
    rcases RootPairing.IsReduced.eq_or_eq_neg
      (P := Φ.pairing) (i : ι) (j : ι) hdepAmbient with hij | hij
    · left
      rw [Φ.rootSubsystemPairing_root U hspan,
        Φ.rootSubsystemPairing_root U hspan]
      exact Subtype.ext hij
    · right
      rw [Φ.rootSubsystemPairing_root U hspan,
        Φ.rootSubsystemPairing_root U hspan]
      apply Subtype.ext
      change Φ.pairing.root (i : ι) = -Φ.pairing.root (j : ι)
      exact hij

omit [DecidableEq ι] in
theorem EuclideanRootSystem.rootSubsystemPairing_coroot_apply
    (U : Submodule ℝ E) (hspan : Φ.IsRootSpanned U)
    (i : Φ.subsystemIndex U) (x : U) :
    (Φ.rootSubsystemPairing U hspan).coroot' i x =
      2 * ⟪x, Φ.subsystemRoot U i⟫_ℝ /
        ‖Φ.pairing.root i‖ ^ 2 := by
  change ⟪x, Φ.subsystemCorootVector U i⟫_ℝ =
    2 * ⟪x, Φ.subsystemRoot U i⟫_ℝ / ‖Φ.pairing.root i‖ ^ 2
  rw [EuclideanRootSystem.subsystemCorootVector, real_inner_smul_right]
  ring

noncomputable def EuclideanRootSystem.rootSubsystemInnerInvariantForm
    (U : Submodule ℝ E) (hspan : Φ.IsRootSpanned U) :
    (Φ.rootSubsystemPairing U hspan).InvariantForm where
  form := innerₗ U
  symm := isSymm_inner
  ne_zero i := by
    rw [Φ.rootSubsystemPairing_root U hspan]
    change ⟪Φ.subsystemRoot U i, Φ.subsystemRoot U i⟫_ℝ ≠ 0
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (by
      intro hzero
      apply Φ.pairing.ne_zero (i : ι)
      exact congrArg Subtype.val hzero))
  isOrthogonal_reflection i := by
    intro x y
    have hnormBase : ‖Φ.pairing.root i‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (Φ.pairing.ne_zero i)
    have hnorm : ‖Φ.pairing.root i‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 hnormBase
    change ⟪(Φ.rootSubsystemPairing U hspan).reflection i x,
        (Φ.rootSubsystemPairing U hspan).reflection i y⟫_ℝ = ⟪x, y⟫_ℝ
    rw [(Φ.rootSubsystemPairing U hspan).reflection_apply,
      (Φ.rootSubsystemPairing U hspan).reflection_apply,
      Φ.rootSubsystemPairing_coroot_apply U hspan,
      Φ.rootSubsystemPairing_coroot_apply U hspan,
      Φ.rootSubsystemPairing_root U hspan]
    rw [inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    have hnormSubtype : ‖Φ.subsystemRoot U i‖ ^ 2 =
        ‖Φ.pairing.root i‖ ^ 2 := by rfl
    rw [hnormSubtype, real_inner_comm (Φ.subsystemRoot U i) x,
      real_inner_comm (Φ.subsystemRoot U i) y]
    field_simp [hnorm, hnormBase]
    ring

noncomputable def EuclideanRootSystem.rootSubsystem
    (U : Submodule ℝ E) (hspan : Φ.IsRootSpanned U) :
    EuclideanRootSystem (Φ.subsystemIndex U) U where
  pairing := Φ.rootSubsystemPairing U hspan
  isRootSystem := inferInstance
  isCrystallographic := inferInstance
  isReduced := inferInstance
  innerInvariantForm := Φ.rootSubsystemInnerInvariantForm U hspan
  innerInvariantForm_apply := by
    intro x y
    rfl

omit [DecidableEq ι] in
@[simp]
theorem EuclideanRootSystem.rootSubsystem_pairing
    (U : Submodule ℝ E) (hspan : Φ.IsRootSpanned U) :
    (Φ.rootSubsystem U hspan).pairing = Φ.rootSubsystemPairing U hspan := rfl

omit [DecidableEq ι] in
theorem EuclideanRootSystem.rootSubsystem_rootSet
    (U : Submodule ℝ E) (hspan : Φ.IsRootSpanned U) :
    (Φ.rootSubsystem U hspan).rootSet =
      {x : U | (x : E) ∈ Φ.rootSet} := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨(i : ι), rfl⟩
  · rintro ⟨i, hi⟩
    have hiU : Φ.pairing.root i ∈ U := by
      rw [hi]
      exact x.property
    let j : Φ.subsystemIndex U := ⟨i, hiU⟩
    refine ⟨j, ?_⟩
    apply Subtype.ext
    exact hi

omit [DecidableEq ι] in
theorem EuclideanRootSystem.rootSubsystem_rootPolytope
    (U : Submodule ℝ E) (hspan : Φ.IsRootSpanned U) :
    (Φ.rootSubsystem U hspan).rootPolytope =
      convexHull ℝ {x : U | (x : E) ∈ Φ.rootSet} := by
  rw [EuclideanRootSystem.rootPolytope, Φ.rootSubsystem_rootSet U hspan]

omit [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ E] in
theorem EuclideanRootSystem.subsystemIndex_nonempty
    (U : Submodule ℝ E) (hspan : Φ.IsRootSpanned U) [Nontrivial U] :
    Nonempty (Φ.subsystemIndex U) := by
  by_contra hnone
  haveI : IsEmpty (Φ.subsystemIndex U) := not_nonempty_iff.mp hnone
  have hrange : Set.range (Φ.subsystemRoot U) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    rcases hx with ⟨i, rfl⟩
    exact isEmptyElim i
  have htop : (⊥ : Submodule ℝ U) = ⊤ := by
    rw [← hspan, hrange, Submodule.span_empty]
  have hsub : Subsingleton U := ⟨fun x y => by
    have hx : x ∈ (⊥ : Submodule ℝ U) := by rw [htop]; trivial
    have hy : y ∈ (⊥ : Submodule ℝ U) := by rw [htop]; trivial
    simpa using hx.trans hy.symm⟩
  exact not_subsingleton U hsub

end RootPolytopeProjections
