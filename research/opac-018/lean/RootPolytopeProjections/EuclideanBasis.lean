import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.BilinearForm.Properties
import RootPolytopeProjections.DualBasisExpansion
import RootPolytopeProjections.EuclideanRootSystem

/-!
# Simple-root dual bases in the Euclidean carrier

This file constructs the inner-product dual basis and the fundamental weights
used verbatim in the manuscript.
-/

namespace RootPolytopeProjections

open Module
open scoped InnerProductSpace

variable {ι E : Type*}
  [Fintype ι]
  [DecidableEq ι]
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem innerBilinForm_nondegenerate :
    (innerₗ E).Nondegenerate := by
  apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
  intro x hx
  exact (inner_self_eq_zero).mp (hx x)

noncomputable def EuclideanRootSystem.simpleRootBasis
    (Φ : EuclideanRootSystem ι E) (b : Φ.pairing.Base) :
    Basis b.support ℝ E := by
  letI : Φ.pairing.IsRootSystem := Φ.isRootSystem
  exact b.toWeightBasis

omit [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ E] in
@[simp]
theorem EuclideanRootSystem.simpleRootBasis_apply
    (Φ : EuclideanRootSystem ι E) (b : Φ.pairing.Base)
    (i : b.support) :
    Φ.simpleRootBasis b i = Φ.pairing.root i := by
  letI : Φ.pairing.IsRootSystem := Φ.isRootSystem
  simp [EuclideanRootSystem.simpleRootBasis]

noncomputable def EuclideanRootSystem.simpleRootDualBasis
    (Φ : EuclideanRootSystem ι E) (b : Φ.pairing.Base) :
    Basis b.support ℝ E := by
  classical
  exact LinearMap.BilinForm.dualBasis (innerₗ E)
    innerBilinForm_nondegenerate (Φ.simpleRootBasis b)

theorem EuclideanRootSystem.inner_simpleRootDualBasis_simpleRootBasis
    (Φ : EuclideanRootSystem ι E) (b : Φ.pairing.Base)
    (i j : b.support) :
    ⟪Φ.simpleRootDualBasis b i, Φ.pairing.root j⟫_ℝ =
      if j = i then 1 else 0 := by
  classical
  rw [← Φ.simpleRootBasis_apply b j]
  exact LinearMap.BilinForm.apply_dualBasis_left
    innerBilinForm_nondegenerate (Φ.simpleRootBasis b) i j

noncomputable def EuclideanRootSystem.rootLengthHalf
    (Φ : EuclideanRootSystem ι E) (i : ι) : ℝ :=
  ‖Φ.pairing.root i‖ ^ 2 / 2

noncomputable def EuclideanRootSystem.fundamentalWeight
    (Φ : EuclideanRootSystem ι E) (b : Φ.pairing.Base)
    (i : b.support) : E :=
  Φ.rootLengthHalf i • Φ.simpleRootDualBasis b i

theorem EuclideanRootSystem.inner_fundamentalWeight_simpleRoot
    (Φ : EuclideanRootSystem ι E) (b : Φ.pairing.Base)
    (i j : b.support) :
    ⟪Φ.fundamentalWeight b i, Φ.pairing.root j⟫_ℝ =
      if j = i then Φ.rootLengthHalf i else 0 := by
  classical
  rw [EuclideanRootSystem.fundamentalWeight, real_inner_smul_left,
    Φ.inner_simpleRootDualBasis_simpleRootBasis b i j]
  split <;> simp_all

omit [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ E] in
theorem EuclideanRootSystem.coroot_apply_mul_root_normSq
    (Φ : EuclideanRootSystem ι E) (b : Φ.pairing.Base)
    (j : ι) (x : E) :
    Φ.pairing.coroot' j x * ‖Φ.pairing.root j‖ ^ 2 =
      2 * ⟪x, Φ.pairing.root j⟫_ℝ := by
  let basis := Φ.simpleRootBasis b
  let c := basis.repr x
  have hx : (∑ k : b.support, c k • Φ.pairing.root k) = x := by
    simpa [basis, c] using basis.sum_repr x
  have hroot (k : b.support) :
      2 * ⟪Φ.pairing.root k, Φ.pairing.root j⟫_ℝ =
        Φ.pairing.pairing k j * ‖Φ.pairing.root j‖ ^ 2 := by
    have h := Φ.innerInvariantForm.two_mul_apply_root_root k j
    simpa [Φ.innerInvariantForm_apply] using h
  rw [← hx, map_sum, sum_inner]
  simp_rw [LinearMap.map_smul, real_inner_smul_left,
    Φ.pairing.root_coroot'_eq_pairing]
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  change c k * Φ.pairing.pairing k j * ‖Φ.pairing.root j‖ ^ 2 =
    2 * (c k * ⟪Φ.pairing.root k, Φ.pairing.root j⟫_ℝ)
  rw [mul_assoc, ← hroot k]
  ring

end RootPolytopeProjections
