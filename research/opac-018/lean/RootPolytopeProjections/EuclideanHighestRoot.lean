import RootPolytopeProjections.EuclideanBasis
import RootPolytopeProjections.HighestRoot

/-!
# Highest-root coefficients in the Euclidean carrier

This file binds the maximal-height positive root to the paper's fundamental
weight and proves the exact pairing identity `(theta, omega_i) = m_i d_i`.
-/

namespace RootPolytopeProjections

open Module
open scoped BigOperators InnerProductSpace

variable {ι E : Type*}
  [Fintype ι]
  [Nonempty ι]
  [DecidableEq ι]
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable (Φ : EuclideanRootSystem ι E) (b : Φ.pairing.Base)

noncomputable def EuclideanRootSystem.highestRootIndex : ι :=
  maximalHeightPositiveRootIndex Φ.pairing b

noncomputable def EuclideanRootSystem.highestRootCoefficient
    (i : ι) : ℤ :=
  rootCoefficient Φ.pairing b (Φ.highestRootIndex b) i

omit [DecidableEq ι] [FiniteDimensional ℝ E] in
theorem EuclideanRootSystem.highestRootCoefficient_pos
    [Φ.pairing.IsIrreducible] (i : b.support) :
    0 < Φ.highestRootCoefficient b i := by
  letI : Φ.pairing.IsRootSystem := Φ.isRootSystem
  letI : Φ.pairing.IsCrystallographic := Φ.isCrystallographic
  letI : Φ.pairing.IsReduced := Φ.isReduced
  exact maximalHeightPositiveRootCoefficient_pos Φ.pairing b i

theorem EuclideanRootSystem.inner_highestRoot_fundamentalWeight
    [Φ.pairing.IsIrreducible] (i : b.support) :
    ⟪Φ.pairing.root (Φ.highestRootIndex b), Φ.fundamentalWeight b i⟫_ℝ =
      (Φ.highestRootCoefficient b i : ℝ) * Φ.rootLengthHalf i := by
  letI : Φ.pairing.IsRootSystem := Φ.isRootSystem
  letI : Φ.pairing.IsCrystallographic := Φ.isCrystallographic
  letI : Φ.pairing.IsReduced := Φ.isReduced
  let θ := Φ.highestRootIndex b
  have hinner (j : ι) (hj : j ∈ b.support) :
      ⟪Φ.pairing.root j, Φ.fundamentalWeight b i⟫_ℝ =
        if j = i then Φ.rootLengthHalf i else 0 := by
    rw [real_inner_comm]
    simpa [Subtype.ext_iff] using
      Φ.inner_fundamentalWeight_simpleRoot b i ⟨j, hj⟩
  rw [root_eq_sum_rootCoefficient Φ.pairing b θ, sum_inner]
  simp_rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left]
  calc
    (∑ j ∈ b.support,
        (rootCoefficient Φ.pairing b θ j : ℝ) *
          ⟪Φ.pairing.root j, Φ.fundamentalWeight b i⟫_ℝ) =
        ∑ j ∈ b.support,
          if j = (i : ι) then
            (rootCoefficient Φ.pairing b θ j : ℝ) *
              Φ.rootLengthHalf i
          else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hinner j hj]
      split <;> simp_all
    _ = (Φ.highestRootCoefficient b i : ℝ) * Φ.rootLengthHalf i := by
      simp [i.property, EuclideanRootSystem.highestRootCoefficient,
        EuclideanRootSystem.highestRootIndex, θ]

end RootPolytopeProjections
