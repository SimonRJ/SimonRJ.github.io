import RootPolytopeProjections.ConvexAverage
import RootPolytopeProjections.CoreInequality
import RootPolytopeProjections.DualBasisNonnegative
import RootPolytopeProjections.DynkinGraph
import RootPolytopeProjections.OrthogonalNorm
import RootPolytopeProjections.WeylChamber

/-!
# The quantitative gauge bound in an antidominant chamber

This is the direct-paper inequality on a complete Euclidean root-system
carrier.  The vector need not itself be a root; its coefficients only need the
literal scaled integral condition supplied later by the ambient root.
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

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] [FiniteDimensional ℝ E] in
theorem EuclideanRootSystem.rootPolytope_neg_mem
    {x : E} (hx : x ∈ Φ.rootPolytope) : -x ∈ Φ.rootPolytope := by
  have hroots : -Φ.rootSet = Φ.rootSet := by
    ext y
    constructor
    · intro hy
      have hny : -y ∈ Φ.rootSet := Set.mem_neg.mp hy
      simpa using Φ.neg_mem_rootSet hny
    · intro hy
      exact Set.mem_neg.mpr (Φ.neg_mem_rootSet hy)
  have hpoly : -Φ.rootPolytope = Φ.rootPolytope := by
    calc
      -Φ.rootPolytope = convexHull ℝ (-Φ.rootSet) := by
        rw [EuclideanRootSystem.rootPolytope, convexHull_neg]
      _ = Φ.rootPolytope := by
        rw [hroots, EuclideanRootSystem.rootPolytope]
  have hneg : -x ∈ -Φ.rootPolytope := Set.neg_mem_neg.mpr hx
  rwa [hpoly] at hneg

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] [FiniteDimensional ℝ E] in
theorem EuclideanRootSystem.zero_mem_rootPolytope
    [Nonempty b.support] : (0 : E) ∈ Φ.rootPolytope := by
  let i : b.support := Classical.choice inferInstance
  have hi : Φ.pairing.root i ∈ Φ.rootPolytope :=
    subset_convexHull ℝ Φ.rootSet (Φ.root_mem_rootSet i)
  have hni : -Φ.pairing.root i ∈ Φ.rootPolytope :=
    Φ.rootPolytope_neg_mem hi
  have hzero := (convex_convexHull ℝ Φ.rootSet) hi hni
    (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  simpa [EuclideanRootSystem.rootPolytope] using hzero

omit [Nonempty ι] in
theorem EuclideanRootSystem.inner_simpleRootDualBasis_nonneg
    (i j : b.support) :
    0 ≤ ⟪Φ.simpleRootDualBasis b i, Φ.simpleRootDualBasis b j⟫_ℝ := by
  simpa only [EuclideanRootSystem.simpleRootDualBasis] using
    inner_dualBasis_nonneg_of_pairwise_inner_nonpos
      (Φ.simpleRootBasis b)
      (fun i j hij => by
        simpa only [Φ.simpleRootBasis_apply b] using
          Φ.simpleRoot_inner_nonpos_of_ne b i j hij)
      i j

omit [Nonempty ι] in
theorem EuclideanRootSystem.antidominant_mem_smul_and_le_norm_sq_div
    [Nonempty b.support]
    (x : E) (d : ℝ) (s : b.support → ℝ)
    (hd : 0 < d)
    (hs : ∀ i, s i = 0 ∨ 1 ≤ s i)
    (hcoeff : ∀ i : b.support,
      ⟪x, Φ.pairing.root i⟫_ℝ = -(d * s i)) :
    ∃ r : ℝ, 0 ≤ r ∧ x ∈ r • Φ.rootPolytope ∧ r ≤ ‖x‖ ^ 2 / d := by
  let dual : b.support → E := fun i => Φ.simpleRootDualBasis b i
  let h : b.support → ℝ := fun i => ‖dual i‖ ^ 2
  let xi : b.support → E := fun i => (d * s i) • dual i
  let r : b.support → ℝ := fun i => d * s i * h i
  have hsnonneg (i : b.support) : 0 ≤ s i := by
    rcases hs i with hzero | hone
    · simp [hzero]
    · exact hone.trans' zero_le_one
  have hrnonneg (i : b.support) : 0 ≤ r i :=
    mul_nonneg (mul_nonneg hd.le (hsnonneg i)) (sq_nonneg _)
  have hxi (i : b.support) : xi i ∈ r i • Φ.rootPolytope := by
    let di := Φ.rootLengthHalf i
    let qi := d * s i / di
    have hdi : 0 < di := Φ.rootLengthHalf_pos i
    rcases Φ.fundamentalWeight_mem_simpleRootAverage_smul b i with
      ⟨z, hz, hzω⟩
    refine ⟨z, hz, ?_⟩
    have hscaled := congrArg (fun v : E => qi • v) hzω
    have hqdi : qi * di = d * s i := by
      dsimp [qi]
      field_simp [hdi.ne']
    rw [EuclideanRootSystem.fundamentalWeight,
      smul_smul, smul_smul, ← mul_assoc, hqdi] at hscaled
    change r i • z = xi i
    simpa [r, xi, h, dual, di, mul_assoc] using hscaled
  have hsumMem := finset_sum_mem_sum_smul_of_mem_smul
    Φ.rootPolytope (convex_convexHull ℝ Φ.rootSet)
    (Φ.zero_mem_rootPolytope b) Finset.univ r xi
    (fun i hi => hrnonneg i) (fun i hi => hxi i)
  have hdual (i j : b.support) :
      ⟪dual i, Φ.simpleRootBasis b j⟫_ℝ =
        if i = j then 1 else 0 := by
    simpa [dual, eq_comm] using
      Φ.inner_simpleRootDualBasis_simpleRootBasis b i j
  have hexpansion : x =
      ∑ i : b.support, ⟪x, Φ.pairing.root i⟫_ℝ • dual i := by
    simpa [dual] using
      (sum_inner_smul_of_inner_dual_basis
        (Φ.simpleRootBasis b) dual hdual x).symm
  have hnegx : -x = ∑ i : b.support, xi i := by
    rw [hexpansion, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hcoeff i]
    simp [xi, dual]
  have hsumR : (∑ i : b.support, r i) =
      d * ∑ i : b.support, s i * h i := by
    simp [r, Finset.mul_sum, mul_assoc]
  have htotalNonneg : 0 ≤ d * ∑ i : b.support, s i * h i :=
    mul_nonneg hd.le (Finset.sum_nonneg fun i hi =>
      mul_nonneg (hsnonneg i) (sq_nonneg _))
  have hmemNeg : -x ∈ (d * ∑ i : b.support, s i * h i) •
      Φ.rootPolytope := by
    rw [hnegx, ← hsumR]
    exact hsumMem
  have hmemPos : x ∈ (d * ∑ i : b.support, s i * h i) •
      Φ.rootPolytope := by
    rcases hmemNeg with ⟨z, hz, hzEq⟩
    refine ⟨-z, Φ.rootPolytope_neg_mem hz, ?_⟩
    have hnegEq := congrArg Neg.neg hzEq
    simpa using hnegEq
  have hcross (i j : b.support) (hij : i ≠ j) :
      0 ≤ ⟪x, Φ.pairing.root i⟫_ℝ *
        ⟪x, Φ.pairing.root j⟫_ℝ * ⟪dual i, dual j⟫_ℝ := by
    rw [hcoeff i, hcoeff j]
    calc
      0 ≤ d ^ 2 * (s i * s j * ⟪dual i, dual j⟫_ℝ) :=
        mul_nonneg (sq_nonneg d)
          (mul_nonneg (mul_nonneg (hsnonneg i) (hsnonneg j))
            (Φ.inner_simpleRootDualBasis_nonneg b i j))
      _ = (-(d * s i)) * (-(d * s j)) * ⟪dual i, dual j⟫_ℝ := by ring
  have hnormLower : d ^ 2 * ∑ i : b.support, (s i) ^ 2 * h i ≤ ‖x‖ ^ 2 := by
    rw [hexpansion]
    calc
      d ^ 2 * ∑ i : b.support, (s i) ^ 2 * h i =
          ∑ i : b.support,
            (⟪x, Φ.pairing.root i⟫_ℝ) ^ 2 * ‖dual i‖ ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [hcoeff i]
        simp only [h]
        ring
      _ ≤ ‖∑ i : b.support,
          ⟪x, Φ.pairing.root i⟫_ℝ • dual i‖ ^ 2 :=
        sum_sq_norm_le_norm_sum_sq_of_pairwise_weighted_inner_nonneg
          dual (fun i => ⟪x, Φ.pairing.root i⟫_ℝ) hcross
  have hlinear := weighted_linear_le_quadratic d s h hd.le hs
    (fun i => sq_nonneg ‖dual i‖)
  refine ⟨d * ∑ i, s i * h i, htotalNonneg, hmemPos, ?_⟩
  calc
    d * ∑ i, s i * h i ≤ d * ∑ i, (s i) ^ 2 * h i := hlinear
    _ = (d ^ 2 * ∑ i, (s i) ^ 2 * h i) / d := by
      field_simp [hd.ne']
    _ ≤ ‖x‖ ^ 2 / d := (div_le_div_iff_of_pos_right hd).2 hnormLower

omit [Nonempty ι] in
theorem EuclideanRootSystem.antidominant_gauge_le_norm_sq_div
    [Nonempty b.support]
    (x : E) (d : ℝ) (s : b.support → ℝ)
    (hd : 0 < d)
    (hs : ∀ i, s i = 0 ∨ 1 ≤ s i)
    (hcoeff : ∀ i : b.support,
      ⟪x, Φ.pairing.root i⟫_ℝ = -(d * s i)) :
    gauge Φ.rootPolytope x ≤ ‖x‖ ^ 2 / d := by
  obtain ⟨r, hr, hx, hrle⟩ :=
    Φ.antidominant_mem_smul_and_le_norm_sq_div b x d s hd hs hcoeff
  exact (gauge_le_of_mem hr hx).trans hrle

end RootPolytopeProjections
