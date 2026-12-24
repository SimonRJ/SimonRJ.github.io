import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.RootSystem.CartanMatrix

/-!
# Maximal-height positive roots

Mathlib provides bases, integer coordinates, heights, and positive-root
induction for finite root pairings, but no packaged highest root.  This file
constructs the maximal-height positive-root index directly from the finite
root index.  Dominance and full support are proved in subsequent producers.
-/

namespace RootPolytopeProjections

open Module
open FaithfulSMul (algebraMap_injective)

variable {ι M N : Type*}
  [Fintype ι]
  [Nonempty ι]
  [AddCommGroup M]
  [Module ℝ M]
  [AddCommGroup N]
  [Module ℝ N]

variable (P : RootPairing ι ℝ M N) (b : P.Base)

noncomputable def positiveRootIndices : Finset ι :=
  by
    classical
    exact Finset.univ.filter b.IsPos

theorem positiveRootIndices_nonempty : (positiveRootIndices P b).Nonempty := by
  obtain ⟨i, hi⟩ := b.support_nonempty
  exact ⟨i, by simp [positiveRootIndices, b.isPos_of_mem_support hi]⟩

private theorem exists_maximalHeightPositiveRootIndex :
    ∃ i ∈ positiveRootIndices P b,
      ∀ j ∈ positiveRootIndices P b, b.height j ≤ b.height i :=
  Finset.exists_max_image (positiveRootIndices P b) b.height
    (positiveRootIndices_nonempty P b)

noncomputable def maximalHeightPositiveRootIndex : ι :=
  (exists_maximalHeightPositiveRootIndex P b).choose

theorem maximalHeightPositiveRootIndex_mem :
    maximalHeightPositiveRootIndex P b ∈ positiveRootIndices P b :=
  (exists_maximalHeightPositiveRootIndex P b).choose_spec.1

theorem maximalHeightPositiveRootIndex_isPos :
    b.IsPos (maximalHeightPositiveRootIndex P b) := by
  classical
  exact (Finset.mem_filter.mp (maximalHeightPositiveRootIndex_mem P b)).2

theorem height_le_maximalHeightPositiveRootIndex
    {j : ι} (hj : b.IsPos j) :
    b.height j ≤ b.height (maximalHeightPositiveRootIndex P b) := by
  classical
  exact (exists_maximalHeightPositiveRootIndex P b).choose_spec.2 j
    (by simp [positiveRootIndices, hj])

theorem maximalHeightPositiveRoot_pairingIn_nonneg
    [P.IsCrystallographic] [P.IsReduced]
    {j : ι} (hj : j ∈ b.support) :
    0 ≤ P.pairingIn ℤ (maximalHeightPositiveRootIndex P b) j := by
  let θ := maximalHeightPositiveRootIndex P b
  have hθpos : b.IsPos θ := maximalHeightPositiveRootIndex_isPos P b
  by_contra! hneg
  have hne : P.root θ ≠ -P.root j := by
    letI := P.indexNeg
    intro heq
    have hindex : θ = -j := P.root.injective (by simpa using heq)
    have hnegPos : b.IsPos (-j) := hindex ▸ hθpos
    exact (RootPairing.Base.IsPos.neg_iff_not b j).mp hnegPos
      (b.isPos_of_mem_support hj)
  obtain ⟨k, hk⟩ := P.root_add_root_mem_of_pairingIn_neg hneg hne
  have hkpos : b.IsPos k :=
    hθpos.add (b.isPos_of_mem_support hj) hk
  have hmax : b.height k ≤ b.height θ :=
    height_le_maximalHeightPositiveRootIndex P b hkpos
  have hheight : b.height k = b.height θ + b.height j :=
    b.height_add hk
  have hjheight : b.height j = 1 := b.height_one_of_mem_support hj
  omega

noncomputable def rootCoefficient (i j : ι) : ℤ :=
  (b.exists_root_eq_sum_int i).choose j

omit [Fintype ι] [Nonempty ι] in
theorem root_eq_sum_rootCoefficient (i : ι) :
    P.root i = ∑ j ∈ b.support, (rootCoefficient P b i j) • P.root j :=
  (b.exists_root_eq_sum_int i).choose_spec.2.2

omit [Fintype ι] [Nonempty ι] in
theorem rootCoefficient_support (i : ι) :
    Function.support (rootCoefficient P b i) ⊆ b.support :=
  (b.exists_root_eq_sum_int i).choose_spec.1

omit [Fintype ι] [Nonempty ι] in
theorem rootCoefficient_sign (i : ι) :
    0 < rootCoefficient P b i ∨ rootCoefficient P b i < 0 :=
  (b.exists_root_eq_sum_int i).choose_spec.2.1

omit [Fintype ι] [Nonempty ι] in
theorem rootCoefficient_nonneg_of_isPos
    {i : ι} (hi : b.IsPos i) (j : ι) :
    0 ≤ rootCoefficient P b i j := by
  rcases rootCoefficient_sign P b i with hpos | hneg
  · exact hpos.le j
  · have hheight : b.height i ≤ 0 := by
      rw [b.height_eq_sum (root_eq_sum_rootCoefficient P b i)]
      exact Finset.sum_nonpos fun k hk => hneg.le k
    exact False.elim ((not_lt_of_ge hheight) hi)

theorem maximalHeightPositiveRootCoefficient_nonneg (j : ι) :
    0 ≤ rootCoefficient P b (maximalHeightPositiveRootIndex P b) j :=
  rootCoefficient_nonneg_of_isPos P b
    (maximalHeightPositiveRootIndex_isPos P b) j

omit [Fintype ι] [Nonempty ι] in
theorem pairingIn_eq_sum_rootCoefficient
    [P.IsCrystallographic] (i k : ι) :
    P.pairingIn ℤ i k =
      ∑ j ∈ b.support,
        rootCoefficient P b i j * P.pairingIn ℤ j k := by
  apply algebraMap_injective ℤ ℝ
  simp_rw [P.algebraMap_pairingIn ℤ, map_sum, map_mul,
    P.algebraMap_pairingIn ℤ,
    ← P.root_coroot'_eq_pairing]
  simp [root_eq_sum_rootCoefficient P b i]

theorem maximalHeightPositiveRootCoefficient_pos
    [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
    (j : b.support) :
    0 < rootCoefficient P b (maximalHeightPositiveRootIndex P b) j := by
  classical
  let θ := maximalHeightPositiveRootIndex P b
  have hcoeff_nonneg (k : ι) : 0 ≤ rootCoefficient P b θ k :=
    maximalHeightPositiveRootCoefficient_nonneg P b k
  have hstart : ∃ i : b.support, 0 < rootCoefficient P b θ i := by
    by_contra! hnone
    have hzero (i : b.support) : rootCoefficient P b θ i = 0 :=
      le_antisymm (hnone i) (hcoeff_nonneg i)
    have hroot_zero : P.root θ = 0 := by
      rw [root_eq_sum_rootCoefficient P b θ]
      apply Finset.sum_eq_zero
      intro i hi
      rw [hzero ⟨i, hi⟩]
      simp
    exact P.ne_zero θ hroot_zero
  obtain ⟨i, hi⟩ := hstart
  apply b.induction_on_cartanMatrix
    (p := fun k : b.support => 0 < rootCoefficient P b θ k) hi
  intro i' j' hi' hji
  have hj_nonneg : 0 ≤ rootCoefficient P b θ j' := hcoeff_nonneg j'
  by_contra! hj_nonpos
  have hj_zero : rootCoefficient P b θ j' = 0 :=
    le_antisymm hj_nonpos hj_nonneg
  have hij : i' ≠ j' := by
    intro hij
    subst j'
    linarith
  have hij_rev : b.cartanMatrix i' j' ≠ 0 := by
    intro hzero_ij
    exact hji ((b.cartanMatrix_apply_eq_zero_iff_symm).mp hzero_ij)
  have hpair_ij : b.cartanMatrix i' j' < 0 :=
    lt_of_le_of_ne (b.cartanMatrix_le_zero_of_ne i' j' hij) hij_rev
  have hterm_nonpos (k : ι) (hk : k ∈ b.support) :
      rootCoefficient P b θ k * P.pairingIn ℤ k j' ≤ 0 := by
    by_cases hkj : k = j'
    · subst k
      simp [hj_zero]
    · exact mul_nonpos_of_nonneg_of_nonpos (hcoeff_nonneg k)
        (b.pairingIn_le_zero_of_ne hkj hk j'.property)
  have hterm_strict :
      rootCoefficient P b θ i' * P.pairingIn ℤ i' j' < 0 := by
    exact mul_neg_of_pos_of_neg hi' hpair_ij
  have hsum_neg :
      (∑ k ∈ b.support,
        rootCoefficient P b θ k * P.pairingIn ℤ k j') < 0 := by
    exact Finset.sum_neg' hterm_nonpos ⟨i', i'.property, hterm_strict⟩
  have hpair_neg : P.pairingIn ℤ θ j' < 0 := by
    rw [pairingIn_eq_sum_rootCoefficient P b θ j']
    exact hsum_neg
  exact (not_lt_of_ge
    (maximalHeightPositiveRoot_pairingIn_nonneg P b j'.property)) hpair_neg

end RootPolytopeProjections
