import SignLaws.LongBeads
import AllProbability

/-!
# Sums over the beads of a random partition

The bead sets of the partitions of `n` are weighed by an exponential weight. Under this
weight the beads are independent. The weight of all bead sets of size `n` together is at
least the inverse of a power of `n`, so that exponential bounds for independent beads hold
for the uniform distribution as well.
-/
noncomputable section
open Finset Real
namespace SignLaws.Long
open OPAC038 OPAC038.Singletons OPAC038.Tilt OPAC038.Tilt.ExactDegree

variable {n L : ℕ}

/-- The position of the bead `i`, measured from the middle. -/
def site (n i : ℕ) : ℝ := (i:ℝ) - n + 1/2

/-- The probability that the place `i` carries a bead. -/
def occ (n L i : ℕ) : ℝ := 1/(1+exp (site n i/L))

theorem occ_pos (n L i : ℕ) : 0 < occ n L i := by unfold occ; positivity
theorem occ_lt (n L i : ℕ) : occ n L i < 1 := by
  unfold occ
  rw [div_lt_one (by positivity)]
  linarith [exp_pos (site n i/L)]

def base (L : ℕ) (t : ℝ) := 1-exp (-(t/L))

theorem base_pos (hL : 0 < L) {t : ℝ} (ht : 0 < t) : 0 < base L t := by
  unfold base
  have : 0 < t/L := by positivity
  linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr this)]
theorem base_le (t : ℝ) : base L t ≤ 1 := by unfold base; linarith [exp_pos (-(t/L))]
theorem base_mono {s t : ℝ} (h : s ≤ t) : base L s ≤ base L t := by
  unfold base
  have : s/L ≤ t/L := by gcongr
  linarith [exp_le_exp.mpr (neg_le_neg this)]

theorem base_half (hL : 0 < L) : 1/(2*(L:ℝ)+1) ≤ base L (1/2) := by
  unfold base
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  have a := Real.add_one_le_exp ((1/2:ℝ)/L)
  rw [Real.exp_neg]
  have b : (exp ((1/2:ℝ)/L))⁻¹ ≤ ((1/2:ℝ)/L+1)⁻¹ := inv_anti₀ (by positivity) a
  have c : ((1/2:ℝ)/L+1)⁻¹ = 1 - 1/(2*(L:ℝ)+1) := by field_simp; ring
  linarith

theorem Z_eq (L n : ℕ) : Z L n = ∏ j ∈ range n, base L ((j:ℝ)+1) := by
  unfold Z
  rw [← Fin.prod_univ_eq_prod_range (fun j => base L ((j:ℝ)+1))]
  refine prod_congr rfl fun i _ => ?_
  unfold base freq part
  push_cast
  rfl

/-- The product over the positive places. -/
def wall (L n : ℕ) : ℝ := ∏ j ∈ range n, (1+exp (-(((j:ℝ)+1/2)/L)))

theorem odd_bound (hL : 0 < L) (n : ℕ) :
    (∏ j ∈ range n, base L (2*(j:ℝ)+1))^2 ≤ Z L n := by
  have pos (t : ℝ) (ht : 0 < t) := base_pos hL ht
  have a : (∏ j ∈ range n, base L (2*(j:ℝ)+1))^2 ≤ ∏ j ∈ range (2*n), base L ((j:ℝ)+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [prod_range_succ,show 2*(n+1) = 2*n+1+1 by ring,prod_range_succ,prod_range_succ,
        mul_pow,mul_assoc]
      refine mul_le_mul ih ?_ (by positivity)
        (prod_nonneg fun j _ => (pos _ (by positivity)).le)
      push_cast
      rw [sq]
      exact mul_le_mul_of_nonneg_left (base_mono (by linarith)) (pos _ (by positivity)).le
  refine a.trans ?_
  rw [Z_eq,two_mul,prod_range_add]
  exact mul_le_of_le_one_right (prod_nonneg fun j _ => (pos _ (by positivity)).le)
    (prod_le_one (fun j _ => (pos _ (by positivity)).le) fun j _ => base_le _)

theorem wall_bound (hL : 0 < L) (n : ℕ) :
    wall L n^2 * (base L (1/2)^2 * Z L n) ≤ 1 := by
  have pos (t : ℝ) (ht : 0 < t) := base_pos hL ht
  have e : wall L n * ∏ j ∈ range n, base L ((j:ℝ)+1/2) = ∏ j ∈ range n, base L (2*(j:ℝ)+1) := by
    unfold wall
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    unfold base
    have : exp (-((2*(j:ℝ)+1)/L)) = exp (-(((j:ℝ)+1/2)/L)) * exp (-(((j:ℝ)+1/2)/L)) := by
      rw [← exp_add]; congr 1; ring
    rw [this]; ring
  have zp : 0 < Z L n := by rw [Z_eq]; exact prod_pos fun j _ => pos _ (by positivity)
  have low : base L (1/2) * Z L n ≤ ∏ j ∈ range n, base L ((j:ℝ)+1/2) := by
    rw [Z_eq]
    cases n with
    | zero => simp [base_le]
    | succ n =>
      rw [prod_range_succ' (fun j : ℕ => base L ((j:ℝ)+1/2)),prod_range_succ]
      have a : ∏ j ∈ range n, base L ((j:ℝ)+1) ≤ ∏ j ∈ range n, base L (((j+1:ℕ):ℝ)+1/2) :=
        prod_le_prod (fun j _ => (pos _ (by positivity)).le)
          fun j _ => base_mono (by push_cast; linarith)
      have b := base_le (L:=L) ((n:ℝ)+1)
      have b' := (pos ((n:ℝ)+1) (by positivity)).le
      have c := (pos (1/2) (by norm_num)).le
      have d : 0 ≤ ∏ j ∈ range n, base L ((j:ℝ)+1) :=
        prod_nonneg fun j _ => (pos _ (by positivity)).le
      have e0 : base L (((0:ℕ):ℝ)+1/2) = base L (1/2) := by norm_num
      rw [e0]
      calc _ = base L (1/2) * ((∏ j ∈ range n, base L ((j:ℝ)+1)) * base L ((n:ℝ)+1)) := rfl
        _ ≤ base L (1/2) * (∏ j ∈ range n, base L ((j:ℝ)+1)) :=
            mul_le_mul_of_nonneg_left (mul_le_of_le_one_right d b) c
        _ ≤ base L (1/2) * ∏ j ∈ range n, base L (((j+1:ℕ):ℝ)+1/2) :=
            mul_le_mul_of_nonneg_left a c
        _ = _ := mul_comm _ _
  have high := odd_bound hL n
  have wp : 0 ≤ wall L n := prod_nonneg fun j _ => by positivity
  have hp := (pos (1/2) (by norm_num))
  have s : wall L n * (base L (1/2) * Z L n) ≤ ∏ j ∈ range n, base L (2*(j:ℝ)+1) := by
    rw [← e]; exact mul_le_mul_of_nonneg_left low wp
  have t := (pow_le_pow_left₀ (by positivity) s 2).trans high
  have u : (wall L n^2 * (base L (1/2)^2 * Z L n)) * Z L n ≤ 1 * Z L n := by
    nlinarith
  exact le_of_mul_le_mul_right u zp

end SignLaws.Long
