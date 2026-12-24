import Mathlib.Combinatorics.SimpleGraph.Acyclic
import RootPolytopeProjections.EuclideanRootSystem

/-!
# The Dynkin graph of a Euclidean root system

The graph is defined directly from the nonzero off-diagonal Cartan entries.
Connectedness for irreducible root systems is derived from Mathlib's
classification-free Cartan induction principle.
-/

namespace RootPolytopeProjections

open Module
open scoped BigOperators InnerProductSpace

theorem sum_diag_adj_upper_eq_zero_of_degree_two
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : V)
    (hdeg : G.degree k = 2) :
    (∑ l : V,
      if l = k then (1 : ℝ) else if G.Adj k l then -1 / 2 else 0) = 0 := by
  rw [show (∑ l : V,
      if l = k then (1 : ℝ) else if G.Adj k l then -1 / 2 else 0) =
      (∑ l : V, if l = k then (1 : ℝ) else 0) +
      ∑ l : V, if G.Adj k l then (-1 / 2 : ℝ) else 0 by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l hl
    by_cases hlk : l = k
    · subst l
      simp
    · simp [hlk]]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [show (∑ l : V, if G.Adj k l then (-1 / 2 : ℝ) else 0) =
      ∑ l ∈ G.neighborFinset k, (-1 / 2 : ℝ) by
    rw [← Finset.sum_filter]
    apply Finset.sum_congr
    · ext x
      simp [SimpleGraph.mem_neighborFinset]
    · intro x hx
      simp]
  rw [Finset.sum_const, nsmul_eq_mul,
    SimpleGraph.card_neighborFinset_eq_degree, hdeg]
  norm_num

variable {ι E : Type*}
  [Fintype ι]
  [Nonempty ι]
  [DecidableEq ι]
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

variable (Φ : EuclideanRootSystem ι E) (b : Φ.pairing.Base)

noncomputable def EuclideanRootSystem.dynkinGraph :
    SimpleGraph b.support := by
  letI : Φ.pairing.IsCrystallographic := Φ.isCrystallographic
  exact
    { Adj := fun i j => i ≠ j ∧ b.cartanMatrix i j ≠ 0
      symm := by
        constructor
        rintro i j ⟨hij, hcartan⟩
        refine ⟨hij.symm, ?_⟩
        intro hzero
        exact hcartan ((b.cartanMatrix_apply_eq_zero_iff_symm).mpr hzero)
      loopless := by
        constructor
        intro i h
        exact h.1 rfl }

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] in
theorem EuclideanRootSystem.dynkinGraph_adj_iff
    [Φ.pairing.IsCrystallographic]
    (i j : b.support) :
    (Φ.dynkinGraph b).Adj i j ↔
      i ≠ j ∧ b.cartanMatrix i j ≠ 0 :=
  Iff.rfl

theorem EuclideanRootSystem.dynkinGraph_connected
    [Φ.pairing.IsIrreducible] :
    (Φ.dynkinGraph b).Connected := by
  letI : Φ.pairing.IsRootSystem := Φ.isRootSystem
  letI : Φ.pairing.IsCrystallographic := Φ.isCrystallographic
  letI : Φ.pairing.IsReduced := Φ.isReduced
  obtain ⟨u, hu⟩ := b.support_nonempty
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨u, hu⟩, fun v => ?_⟩
  apply b.induction_on_cartanMatrix
    (p := fun k : b.support => (Φ.dynkinGraph b).Reachable ⟨u, hu⟩ k)
    SimpleGraph.Reachable.rfl
  intro i j hi hji
  by_cases hij : i = j
  · simpa [hij] using hi
  have hijCartan : b.cartanMatrix i j ≠ 0 := by
    intro hzero
    exact hji ((b.cartanMatrix_apply_eq_zero_iff_symm).mp hzero)
  have hadj : (Φ.dynkinGraph b).Adj i j :=
    (Φ.dynkinGraph_adj_iff b i j).2 ⟨hij, hijCartan⟩
  exact hi.trans hadj.reachable

omit [Nonempty ι] [DecidableEq ι] in
theorem EuclideanRootSystem.simpleRoot_inner_nonpos_of_ne
    (i j : b.support) (hij : i ≠ j) :
    ⟪Φ.pairing.root i, Φ.pairing.root j⟫_ℝ ≤ 0 := by
  letI : Φ.pairing.IsCrystallographic := Φ.isCrystallographic
  have hpInt : Φ.pairing.pairingIn ℤ i j ≤ 0 :=
    b.cartanMatrix_le_zero_of_ne i j hij
  have hp : Φ.pairing.pairing i j ≤ 0 := by
    rw [← Φ.pairing.algebraMap_pairingIn ℤ]
    change (Φ.pairing.pairingIn ℤ i j : ℝ) ≤ 0
    exact_mod_cast hpInt
  have hroot := Φ.innerInvariantForm.two_mul_apply_root_root i j
  rw [Φ.innerInvariantForm_apply, Φ.innerInvariantForm_apply,
    real_inner_self_eq_norm_sq] at hroot
  have hmul : Φ.pairing.pairing i j * ‖Φ.pairing.root j‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hp (sq_nonneg _)
  nlinarith

omit [Nonempty ι] [DecidableEq ι] in
theorem EuclideanRootSystem.simpleRoot_inner_le_neg_half_norm_mul_of_adj
    (i j : b.support) (hij : (Φ.dynkinGraph b).Adj i j) :
    ⟪Φ.pairing.root i, Φ.pairing.root j⟫_ℝ ≤
      -(‖Φ.pairing.root i‖ * ‖Φ.pairing.root j‖) / 2 := by
  letI : Φ.pairing.IsCrystallographic := Φ.isCrystallographic
  have hij' : i ≠ j := (Φ.dynkinGraph_adj_iff b i j).1 hij |>.1
  have ha_ne : b.cartanMatrix i j ≠ 0 :=
    (Φ.dynkinGraph_adj_iff b i j).1 hij |>.2
  have hb_ne : b.cartanMatrix j i ≠ 0 := by
    intro hzero
    exact ha_ne ((b.cartanMatrix_apply_eq_zero_iff_symm).mpr hzero)
  have haInt : b.cartanMatrix i j < 0 :=
    lt_of_le_of_ne (b.cartanMatrix_le_zero_of_ne i j hij') ha_ne
  have hbInt : b.cartanMatrix j i < 0 :=
    lt_of_le_of_ne (b.cartanMatrix_le_zero_of_ne j i hij'.symm) hb_ne
  have haInt' : Φ.pairing.pairingIn ℤ i j ≤ -1 := by
    change Φ.pairing.pairingIn ℤ i j < 0 at haInt
    omega
  have hbInt' : Φ.pairing.pairingIn ℤ j i ≤ -1 := by
    change Φ.pairing.pairingIn ℤ j i < 0 at hbInt
    omega
  have ha : Φ.pairing.pairing i j ≤ -1 := by
    rw [← Φ.pairing.algebraMap_pairingIn ℤ]
    change (Φ.pairing.pairingIn ℤ i j : ℝ) ≤ -1
    exact_mod_cast haInt'
  have hb : Φ.pairing.pairing j i ≤ -1 := by
    rw [← Φ.pairing.algebraMap_pairingIn ℤ]
    change (Φ.pairing.pairingIn ℤ j i : ℝ) ≤ -1
    exact_mod_cast hbInt'
  let x := ‖Φ.pairing.root i‖
  let y := ‖Φ.pairing.root j‖
  let z := ⟪Φ.pairing.root i, Φ.pairing.root j⟫_ℝ
  have hx : 0 < x := norm_pos_iff.mpr (Φ.pairing.ne_zero i)
  have hy : 0 < y := norm_pos_iff.mpr (Φ.pairing.ne_zero j)
  have hxy : 0 ≤ x * y := mul_nonneg hx.le hy.le
  have h₁ := Φ.innerInvariantForm.two_mul_apply_root_root i j
  have h₂ := Φ.innerInvariantForm.two_mul_apply_root_root j i
  rw [Φ.innerInvariantForm_apply, Φ.innerInvariantForm_apply,
    real_inner_self_eq_norm_sq] at h₁ h₂
  have h₁' : 2 * z = Φ.pairing.pairing i j * y ^ 2 := by
    simpa [z, y] using h₁
  have h₂' : 2 * z = Φ.pairing.pairing j i * x ^ 2 := by
    simpa [z, x, real_inner_comm] using h₂
  have hz : z < 0 := by
    have hneg : Φ.pairing.pairing i j * y ^ 2 < 0 :=
      mul_neg_of_neg_of_pos (lt_of_le_of_lt ha (by norm_num)) (sq_pos_of_pos hy)
    nlinarith [h₁']
  have hab : 1 ≤ Φ.pairing.pairing i j * Φ.pairing.pairing j i := by
    have hprod := mul_nonneg
      (show 0 ≤ -Φ.pairing.pairing i j - 1 by linarith)
      (show 0 ≤ -Φ.pairing.pairing j i - 1 by linarith)
    nlinarith
  have hsq :
      4 * z ^ 2 =
        (Φ.pairing.pairing i j * Φ.pairing.pairing j i) *
          (x ^ 2 * y ^ 2) := by
    nlinarith [h₁', h₂']
  have hsq_ge : (x * y / 2) ^ 2 ≤ z ^ 2 := by
    have hnonneg := mul_nonneg
      (sub_nonneg.mpr hab)
      (mul_nonneg (sq_nonneg x) (sq_nonneg y))
    nlinarith [hsq]
  change z ≤ -(x * y) / 2
  nlinarith [hsq_ge]

noncomputable def EuclideanRootSystem.normalizedSimpleRoot
    (i : b.support) : E :=
  ‖Φ.pairing.root i‖⁻¹ • Φ.pairing.root i

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] in
theorem EuclideanRootSystem.norm_normalizedSimpleRoot (i : b.support) :
    ‖Φ.normalizedSimpleRoot b i‖ = 1 := by
  have hnorm : ‖Φ.pairing.root i‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (Φ.pairing.ne_zero i)
  simp [EuclideanRootSystem.normalizedSimpleRoot, norm_smul, hnorm]

omit [Nonempty ι] [DecidableEq ι] in
theorem EuclideanRootSystem.normalizedSimpleRoot_inner_nonpos_of_ne
    (i j : b.support) (hij : i ≠ j) :
    ⟪Φ.normalizedSimpleRoot b i, Φ.normalizedSimpleRoot b j⟫_ℝ ≤ 0 := by
  have hi : 0 ≤ ‖Φ.pairing.root i‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
  have hj : 0 ≤ ‖Φ.pairing.root j‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
  simp only [EuclideanRootSystem.normalizedSimpleRoot]
  rw [real_inner_smul_left, real_inner_smul_right]
  exact mul_nonpos_of_nonneg_of_nonpos hi
    (mul_nonpos_of_nonneg_of_nonpos hj
      (Φ.simpleRoot_inner_nonpos_of_ne b i j hij))

omit [Nonempty ι] [DecidableEq ι] in
theorem EuclideanRootSystem.normalizedSimpleRoot_inner_le_neg_half_of_adj
    (i j : b.support) (hij : (Φ.dynkinGraph b).Adj i j) :
    ⟪Φ.normalizedSimpleRoot b i, Φ.normalizedSimpleRoot b j⟫_ℝ ≤
      -(1 : ℝ) / 2 := by
  let x := ‖Φ.pairing.root i‖
  let y := ‖Φ.pairing.root j‖
  have hx : 0 < x := norm_pos_iff.mpr (Φ.pairing.ne_zero i)
  have hy : 0 < y := norm_pos_iff.mpr (Φ.pairing.ne_zero j)
  have hinner := Φ.simpleRoot_inner_le_neg_half_norm_mul_of_adj b i j hij
  simp only [EuclideanRootSystem.normalizedSimpleRoot]
  rw [real_inner_smul_left, real_inner_smul_right]
  change x⁻¹ * (y⁻¹ * ⟪Φ.pairing.root i, Φ.pairing.root j⟫_ℝ) ≤ -(1 : ℝ) / 2
  calc
    x⁻¹ * (y⁻¹ * ⟪Φ.pairing.root i, Φ.pairing.root j⟫_ℝ) ≤
        x⁻¹ * (y⁻¹ * (-(x * y) / 2)) := by
      gcongr
    _ = -(1 : ℝ) / 2 := by
      field_simp [hx.ne', hy.ne']

omit [Nonempty ι] [DecidableEq ι] in
theorem EuclideanRootSystem.dynkinGraph_acyclic :
    (Φ.dynkinGraph b).IsAcyclic := by
  letI : Φ.pairing.IsRootSystem := Φ.isRootSystem
  letI : Φ.pairing.IsCrystallographic := Φ.isCrystallographic
  rw [SimpleGraph.isAcyclic_iff_free_cycleGraph]
  intro n hn
  rintro ⟨f⟩
  let u : Fin n → E := fun k => Φ.normalizedSimpleRoot b (f k)
  have hdegree (k : Fin n) : (SimpleGraph.cycleGraph n).degree k = 2 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact SimpleGraph.cycleGraph_degree_three_le
  have hpoint (k l : Fin n) :
      ⟪u k, u l⟫_ℝ ≤
        if l = k then (1 : ℝ)
        else if (SimpleGraph.cycleGraph n).Adj k l then -1 / 2 else 0 := by
    by_cases hlk : l = k
    · subst l
      rw [if_pos rfl, real_inner_self_eq_norm_sq]
      simp [u, Φ.norm_normalizedSimpleRoot b]
    · rw [if_neg hlk]
      by_cases hadj : (SimpleGraph.cycleGraph n).Adj k l
      · rw [if_pos hadj]
        exact Φ.normalizedSimpleRoot_inner_le_neg_half_of_adj b
          (f k) (f l) (f.toHom.map_adj hadj)
      · rw [if_neg hadj]
        exact Φ.normalizedSimpleRoot_inner_nonpos_of_ne b
          (f k) (f l) (f.injective.ne (Ne.symm hlk))
  have hrow (k : Fin n) : ∑ l : Fin n, ⟪u k, u l⟫_ℝ ≤ 0 := by
    calc
      (∑ l : Fin n, ⟪u k, u l⟫_ℝ) ≤
          ∑ l : Fin n,
            if l = k then (1 : ℝ)
            else if (SimpleGraph.cycleGraph n).Adj k l then -1 / 2 else 0 :=
        Finset.sum_le_sum fun l hl => hpoint k l
      _ = 0 := sum_diag_adj_upper_eq_zero_of_degree_two
        (SimpleGraph.cycleGraph n) k (hdegree k)
  have hnorm_le : ‖∑ k : Fin n, u k‖ ^ 2 ≤ 0 := by
    calc
      ‖∑ k : Fin n, u k‖ ^ 2 =
          ⟪∑ k : Fin n, u k, ∑ l : Fin n, u l⟫_ℝ :=
        (real_inner_self_eq_norm_sq _).symm
      _ = ∑ k : Fin n, ∑ l : Fin n, ⟪u k, u l⟫_ℝ := by
        rw [sum_inner]
        apply Finset.sum_congr rfl
        intro k hk
        rw [inner_sum]
      _ ≤ 0 := Finset.sum_nonpos fun k hk => hrow k
  have hsum_zero : ∑ k : Fin n, u k = 0 := by
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg (∑ k : Fin n, u k)]
  have hli : LinearIndependent ℝ (fun k : Fin n => b.toWeightBasis (f k)) :=
    b.toWeightBasis.linearIndependent.comp f f.injective
  have hcoeff_zero := Fintype.linearIndependent_iff.mp hli
    (fun k : Fin n => ‖Φ.pairing.root (f k)‖⁻¹)
    (by simpa [u, EuclideanRootSystem.normalizedSimpleRoot,
      b.toWeightBasis_apply] using hsum_zero)
  let k₀ : Fin n := ⟨0, by omega⟩
  have hnorm_ne : ‖Φ.pairing.root (f k₀)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (Φ.pairing.ne_zero (f k₀))
  exact inv_ne_zero hnorm_ne (hcoeff_zero k₀)

end RootPolytopeProjections
