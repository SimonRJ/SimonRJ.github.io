import Hopkins.Depletion
import Hopkins.RescaledTail

/-!
# A padded bound for the full power product

The tangent majorant simultaneously dominates the actual trace and
one. Small additive perturbations of traces therefore cost at most
an exponential in the perturbation times the multiplicity, even on
the zero locus. The ones used by the tail degree are split first.
-/
namespace Hopkins
open Finset

theorem tc_padded {x C t : ℝ} {b : ℕ} (hx : 0 ≤ x) (hC : Real.exp (1/2) ≤ C)
    (ht : 0 ≤ t) : (x+t)^b ≤ Real.exp (b*t) * lowMajorant x C b := by
  have hc := (Real.exp_pos _).trans_le hC
  have h₁ : x ≤ lowMajorant x C 1 := by
    simpa using low_depletion hx hc (show 0 ≤ (1:ℕ) by omega)
  have h₂ : 1 ≤ lowMajorant x C 1 := by
    have h := low_depletion hx hc (show 1 ≤ (1:ℕ) by omega)
    simp only [Nat.sub_self,pow_zero,Nat.cast_one,Int.natCast_one,zpow_neg,zpow_one] at h
    exact h.trans (mul_le_of_le_one_left (hx.trans h₁)
      (by rw [← div_eq_mul_inv,div_le_iff₀ hc,one_mul]; exact hC))
  have hs : x+t ≤ Real.exp t * lowMajorant x C 1 := by
    calc
      _ ≤ lowMajorant x C 1 + t * lowMajorant x C 1 :=
        add_le_add h₁ (le_mul_of_one_le_right ht h₂)
      _ = (t+1) * lowMajorant x C 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp t) (hx.trans h₁)
  apply (pow_le_pow_left₀ (by positivity) hs b).trans_eq
  rw [mul_pow, Real.exp_nat_mul, lowMajorant, lowMajorant, pow_one,mul_pow,
    ← Real.exp_nat_mul ((↑(1:ℕ):ℝ) * (x ^ 2 - C ^ 2) / (2 * C ^ 2)) b,Nat.cast_one]
  congr 3
  ring

private theorem tc_omit_ones {n D : ℕ} (hn : 1 ≤ n) (y : ℕ → ℝ) {f : ℕ → ℕ}
    (hD : D ≤ f 1) :
    (∏ k ∈ range n, y (k+1) ^ (f (k+1))) =
      y 1 ^ D * ∏ k ∈ range n, y (k+1) ^ (omitOnes f D (k+1)) := by
  have h (k : ℕ) : y (k+1) ^ f (k+1) =
      y (k+1) ^ omitOnes f D (k+1) * (if k = 0 then y 1 ^ D else 1) := by
    cases k with
    | zero => simp only [zero_add,omitOnes,if_true,← pow_add,Nat.sub_add_cancel hD]
    | succ k => simp [omitOnes]
  simp_rw [h]
  rw [prod_mul_distrib,mul_comm]
  simp [show 0 < n by omega]

theorem tc_padded_prod_active {n D : ℕ} {r ρ : ℝ} {x C : ℕ → ℝ} {f : ℕ → ℕ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hx : ∀ k, 0 ≤ x k)
    (hC : ∀ k, 1 ≤ k → k ≤ n → 0 < omitOnes f D k → Real.exp (1/2) ≤ C k)
    (hf : ∑ k ∈ range n, f (k+1) ≤ n) (hD : D ≤ f 1) (hx₁ : x 1 ≤ 2*r) :
    (∏ k ∈ range n, (x (k+1)+8*ρ^(k+1))^f (k+1)) ≤
      (2*r+8)^D * Real.exp (8*ρ*n) *
        ∏ k ∈ range n, lowMajorant (x (k+1)) (C (k+1)) (omitOnes f D (k+1)) := by
  let y (k : ℕ) := x k + 8*ρ^k
  let b := omitOnes f D
  have hy (k : ℕ) : 0 ≤ y k := add_nonneg (hx k) (by positivity)
  have h₁ : (y 1)^D ≤ (2*r+8)^D := by
    apply pow_le_pow_left₀ (hy _)
    unfold y
    rw [pow_one]
    linarith
  have hb (k : ℕ) : b k ≤ f k := by
    unfold b omitOnes
    split <;> omega
  have hk (k : ℕ) (hk : k ∈ range n) :
      y (k+1) ^ b (k+1) ≤ Real.exp (8 * ρ * f (k+1)) *
        lowMajorant (x (k+1)) (C (k+1)) (b (k+1)) := by
    have he : (b (k+1) : ℝ) * (8*ρ^(k+1)) ≤ 8*ρ*f (k+1) := by
      rw [mul_comm (8*ρ)]
      apply mul_le_mul (Nat.cast_le.mpr (hb _)) _ (by positivity) (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact pow_le_of_le_one hρ hρ' (by omega)
    by_cases h : b (k+1) = 0
    · simp only [h,Nat.cast_zero,zero_mul] at he
      simpa [h,lowMajorant] using Real.one_le_exp_iff.mpr he
    have hc := hC (k+1) (by omega) (mem_range.mp hk) (Nat.pos_of_ne_zero h)
    apply (tc_padded (b := b (k+1)) (hx _) hc (by positivity : 0 ≤ 8*ρ^(k+1))).trans
    apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he)
    exact mul_nonneg (pow_nonneg ((Real.exp_pos _).trans_le hc).le _) (Real.exp_nonneg _)
  have ht := prod_le_prod (s := range n) (fun k _ => pow_nonneg (hy (k+1)) _) hk
  rw [prod_mul_distrib,← Real.exp_sum,← Finset.mul_sum] at ht
  have hs : (∑ k ∈ range n, (f (k+1) : ℝ)) ≤ (n:ℝ) := by exact_mod_cast hf
  have hprod : 0 ≤ ∏ k ∈ range n, lowMajorant (x (k+1)) (C (k+1)) (b (k+1)) := by
    apply prod_nonneg
    intro k hk'
    by_cases h : b (k+1) = 0
    · simp [h,lowMajorant]
    have hc := hC (k+1) (by omega) (mem_range.mp hk') (Nat.pos_of_ne_zero h)
    exact mul_nonneg (pow_nonneg ((Real.exp_pos _).trans_le hc).le _) (Real.exp_nonneg _)
  rw [tc_omit_ones hn y hD, mul_assoc ((2*r+8)^D)]
  apply mul_le_mul h₁ _ (prod_nonneg fun k _ => pow_nonneg (hy _) _) (by positivity)
  exact ht.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs (by positivity))) hprod)

theorem tc_padded_prod {n D : ℕ} {r ρ : ℝ} {x C : ℕ → ℝ} {f : ℕ → ℕ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hx : ∀ k, 0 ≤ x k) (hC : ∀ k, Real.exp (1/2) ≤ C k)
    (hf : ∑ k ∈ range n, f (k+1) ≤ n) (hD : D ≤ f 1) (hx₁ : x 1 ≤ 2*r) :
    (∏ k ∈ range n, (x (k+1)+8*ρ^(k+1))^f (k+1)) ≤
      (2*r+8)^D * Real.exp (8*ρ*n) *
        ∏ k ∈ range n, lowMajorant (x (k+1)) (C (k+1)) (omitOnes f D (k+1)) :=
  tc_padded_prod_active hn hr hρ hρ' hx (fun k _ _ _ => hC k) hf hD hx₁

end Hopkins
