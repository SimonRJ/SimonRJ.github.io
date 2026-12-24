import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.Submodule
import RootPolytopeProjections.DynkinGraph
import RootPolytopeProjections.EuclideanBasis

/-!
# The maximal-parabolic simple-root subspace

For a selected simple root `alpha`, this file constructs the literal span of
the remaining simple roots, its basis and inner-product dual basis, and the
root polytope of the ambient roots lying in that subspace.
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

abbrev EuclideanRootSystem.deletedIndex (α : b.support) :=
  {i : b.support // i ≠ α}

noncomputable def EuclideanRootSystem.deletedSubspace
    (α : b.support) : Submodule ℝ E :=
  Submodule.span ℝ (Set.range fun i : Φ.deletedIndex b α =>
    Φ.pairing.root (i : b.support))

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] [FiniteDimensional ℝ E] in
theorem EuclideanRootSystem.deletedSimpleLinearIndependent
    (α : b.support) :
    LinearIndependent ℝ
      (fun i : Φ.deletedIndex b α => Φ.pairing.root (i : b.support)) := by
  letI : Φ.pairing.IsRootSystem := Φ.isRootSystem
  have hbase := b.toWeightBasis.linearIndependent.comp
    (fun i : Φ.deletedIndex b α => (i : b.support)) Subtype.coe_injective
  rw [show (fun i : Φ.deletedIndex b α => Φ.pairing.root (i : b.support)) =
    b.toWeightBasis ∘ (fun i : Φ.deletedIndex b α => (i : b.support)) by
      funext i
      simp]
  exact hbase

noncomputable def EuclideanRootSystem.deletedSimpleBasis
    (α : b.support) :
    Basis (Φ.deletedIndex b α) ℝ (Φ.deletedSubspace b α) := by
  exact Basis.span (Φ.deletedSimpleLinearIndependent b α)

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] [FiniteDimensional ℝ E] in
@[simp]
theorem EuclideanRootSystem.deletedSimpleBasis_coe_apply
    (α : b.support) (i : Φ.deletedIndex b α) :
    ((Φ.deletedSimpleBasis b α i : Φ.deletedSubspace b α) : E) =
      Φ.pairing.root (i : b.support) := by
  exact Basis.coe_span_apply (Φ.deletedSimpleLinearIndependent b α) i

noncomputable def EuclideanRootSystem.deletedSimpleDualBasis
    (α : b.support) :
    Basis (Φ.deletedIndex b α) ℝ (Φ.deletedSubspace b α) := by
  classical
  exact LinearMap.BilinForm.dualBasis (innerₗ (Φ.deletedSubspace b α))
    innerBilinForm_nondegenerate (Φ.deletedSimpleBasis b α)

omit [Nonempty ι] in
theorem EuclideanRootSystem.inner_deletedDual_deletedSimple
    (α : b.support) (i j : Φ.deletedIndex b α) :
    ⟪Φ.deletedSimpleDualBasis b α i, Φ.deletedSimpleBasis b α j⟫_ℝ =
      if j = i then 1 else 0 := by
  exact LinearMap.BilinForm.apply_dualBasis_left
    innerBilinForm_nondegenerate (Φ.deletedSimpleBasis b α) i j

noncomputable def EuclideanRootSystem.deletedFundamentalWeight
    (α : b.support) (i : Φ.deletedIndex b α) : Φ.deletedSubspace b α :=
  Φ.rootLengthHalf (i : b.support) • Φ.deletedSimpleDualBasis b α i

omit [Nonempty ι] in
theorem EuclideanRootSystem.inner_deletedFundamentalWeight_deletedSimple
    (α : b.support) (i j : Φ.deletedIndex b α) :
    ⟪Φ.deletedFundamentalWeight b α i, Φ.deletedSimpleBasis b α j⟫_ℝ =
      if j = i then Φ.rootLengthHalf (i : b.support) else 0 := by
  rw [EuclideanRootSystem.deletedFundamentalWeight, real_inner_smul_left,
    Φ.inner_deletedDual_deletedSimple b α i j]
  split <;> simp_all

def EuclideanRootSystem.deletedRootSet
    (α : b.support) : Set (Φ.deletedSubspace b α) :=
  {x | (x : E) ∈ Φ.rootSet}

def EuclideanRootSystem.deletedRootPolytope
    (α : b.support) : Set (Φ.deletedSubspace b α) :=
  convexHull ℝ (Φ.deletedRootSet b α)

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] [FiniteDimensional ℝ E] in
theorem EuclideanRootSystem.deletedSimpleRoot_mem_deletedRootSet
    (α : b.support) (i : Φ.deletedIndex b α) :
    Φ.deletedSimpleBasis b α i ∈ Φ.deletedRootSet b α := by
  change ((Φ.deletedSimpleBasis b α i : Φ.deletedSubspace b α) : E) ∈ Φ.rootSet
  rw [Φ.deletedSimpleBasis_coe_apply b α i]
  exact Φ.root_mem_rootSet (i : b.support)

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] [FiniteDimensional ℝ E] in
theorem EuclideanRootSystem.neg_mem_deletedRootSet
    (α : b.support) {x : Φ.deletedSubspace b α}
    (hx : x ∈ Φ.deletedRootSet b α) :
    -x ∈ Φ.deletedRootSet b α := by
  exact Φ.neg_mem_rootSet hx

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] [FiniteDimensional ℝ E] in
theorem EuclideanRootSystem.zero_mem_deletedRootPolytope
    (α : b.support) [Nonempty (Φ.deletedIndex b α)] :
    (0 : Φ.deletedSubspace b α) ∈ Φ.deletedRootPolytope b α := by
  let i : Φ.deletedIndex b α := Classical.choice inferInstance
  have hi : Φ.deletedSimpleBasis b α i ∈ Φ.deletedRootPolytope b α :=
    subset_convexHull ℝ (Φ.deletedRootSet b α)
      (Φ.deletedSimpleRoot_mem_deletedRootSet b α i)
  have hni : -Φ.deletedSimpleBasis b α i ∈ Φ.deletedRootPolytope b α :=
    subset_convexHull ℝ (Φ.deletedRootSet b α)
      (Φ.neg_mem_deletedRootSet b α
        (Φ.deletedSimpleRoot_mem_deletedRootSet b α i))
  have hzero := (convex_convexHull ℝ (Φ.deletedRootSet b α)) hi hni
    (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  simpa [EuclideanRootSystem.deletedRootPolytope] using hzero

end RootPolytopeProjections
