import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
import Mathlib.LinearAlgebra.RootSystem.WeylGroup

/-!
# Euclidean carrier for finite crystallographic root systems

The paper works with roots in a Euclidean space.  Mathlib's `RootPairing`
separates roots, coroots, and an abstract perfect pairing.  This structure
retains the full Mathlib root-system axioms while naming the invariant form
that is literally the Euclidean inner product used by the paper.  It contains
no projection bound or highest-root conclusion.
-/

namespace RootPolytopeProjections

open Set
open scoped InnerProductSpace

structure EuclideanRootSystem (ι E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  pairing : RootPairing ι ℝ E E
  isRootSystem : pairing.IsRootSystem
  isCrystallographic : pairing.IsCrystallographic
  isReduced : pairing.IsReduced
  innerInvariantForm : pairing.InvariantForm
  innerInvariantForm_apply (x y : E) :
    innerInvariantForm.form x y = ⟪x, y⟫_ℝ

namespace EuclideanRootSystem

variable {ι E : Type*}
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

variable (Φ : EuclideanRootSystem ι E)

def rootSet : Set E := Set.range Φ.pairing.root

def rootPolytope : Set E := convexHull ℝ Φ.rootSet

theorem root_mem_rootSet (i : ι) : Φ.pairing.root i ∈ Φ.rootSet :=
  Set.mem_range_self i

theorem neg_mem_rootSet {x : E} (hx : x ∈ Φ.rootSet) : -x ∈ Φ.rootSet := by
  rcases hx with ⟨i, rfl⟩
  letI := Φ.pairing.indexNeg
  exact ⟨-i, by simp⟩

theorem weylGroupRootRep_inner
    (g : Φ.pairing.weylGroup) (x y : E) :
    ⟪Φ.pairing.weylGroupRootRep g x,
      Φ.pairing.weylGroupRootRep g y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [← Φ.innerInvariantForm_apply, ← Φ.innerInvariantForm_apply]
  exact RootPairing.InvariantForm.apply_weylGroup_smul
    (P := Φ.pairing) (B := Φ.innerInvariantForm) g x y

theorem weylGroupRootRep_root_mem_rootSet
    (g : Φ.pairing.weylGroup) (i : ι) :
    Φ.pairing.weylGroupRootRep g (Φ.pairing.root i) ∈ Φ.rootSet := by
  refine ⟨Φ.pairing.weylGroupToPerm g i, ?_⟩
  exact (Φ.pairing.weylGroup_apply_root g i).symm

theorem weylGroupToPerm_injective
    [Fintype ι] [DecidableEq ι]
    (b : Φ.pairing.Base) :
    Function.Injective Φ.pairing.weylGroupToPerm := by
  letI : Φ.pairing.IsRootSystem := Φ.isRootSystem
  intro g h hperm
  apply Subtype.ext
  apply RootPairing.Equiv.weightHom_injective Φ.pairing
  apply LinearEquiv.toLinearMap_injective
  apply b.toWeightBasis.ext
  intro i
  rw [b.toWeightBasis_apply]
  change g.1 • Φ.pairing.root i = h.1 • Φ.pairing.root i
  rw [← RootPairing.Equiv.root_indexEquiv_eq_smul,
    ← RootPairing.Equiv.root_indexEquiv_eq_smul]
  exact congrArg (fun σ : ι ≃ ι => Φ.pairing.root (σ i)) hperm

end EuclideanRootSystem

end RootPolytopeProjections
