import Hopkins.TCMany
import Hopkins.TCPadded

/-!
# Uniform majorant on the far exterior

The inner integral is evaluated on circles of radius 1/n. The full
power product can then be charged to the padded core majorant without
forming a reciprocal of any actual power sum.
-/
noncomputable section
namespace Hopkins
open Finset

def farFactor (r n D : ℕ) : ℝ :=
  Real.exp 24 * 2^28 * ((n:ℝ)*(2*(r:ℝ)+8))^D

def farMajor (A : Layout) (L n : ℕ) (f : ℕ → ℕ) (C : ℕ → ℝ)
    (z : Fin A.H.length → ℂˣ) : ℝ :=
  ‖coreWeyl A z‖ * ∏ k ∈ range n, lowMajorant (‖tracePower z (k+1)‖) (C (k+1))
    (omitOnes f (tailDegree A.first A.second L) (k+1))

private theorem far_cross_bound {r n : ℕ} (hn : 0 < n) (hrn : r ≤ n) :
    (1 + 1/(n:ℝ)*2)^(8*r) ≤ Real.exp 16 := by
  have hnp : 0 < (n:ℝ) := by positivity
  have h : 1 + 1/(n:ℝ)*2 ≤ Real.exp (1/(n:ℝ)*2) :=
    (add_comm _ _).trans_le (Real.add_one_le_exp _)
  refine (pow_le_pow_left₀ (by positivity) h (8*r)).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_mul,Nat.cast_ofNat]
  have hr : (r:ℝ) ≤ n := by exact_mod_cast hrn
  field_simp
  rw [div_le_iff₀ hnp]
  linarith only [hr]

private theorem far_product_bound {r n D : ℕ} (hn : 0 < n) (hrn : r ≤ n)
    {W B P : ℝ} (hW : 0 ≤ W) (hP : 0 ≤ P)
    (hb : P ≤ (2*(r:ℝ)+8)^D * Real.exp (8*(1/(n:ℝ))*n) * B) :
    W * ((1/(n:ℝ)) ^ D)⁻¹ * 2^28 * (1+1/(n:ℝ)*2)^(8*r) * P ≤
      farFactor r n D * (W * B) := by
  have hnp : 0 < (n:ℝ) := by positivity
  have hρ : 8*(1/(n:ℝ))*n = 8 := by field_simp
  rw [hρ] at hb
  refine (mul_le_mul
    (mul_le_mul_of_nonneg_left (far_cross_bound hn hrn) (by positivity :
      0 ≤ W * ((1/(n:ℝ)) ^ D)⁻¹ * 2^28)) hb hP (by positivity)).trans_eq ?_
  rw [farFactor,one_div,inv_pow,inv_inv,show (24:ℝ) = 16+8 by norm_num,Real.exp_add,mul_pow]
  ring

variable {g g' : ℂ → ℂ} {q₁ q₂ u v : ℝ} {a b : ℂ}

theorem tc_far (ha : PeakWitness g q₁ u a) (hb : PeakWitness g' q₂ v b)
    (A : Layout) (L n : ℕ) (hn : 0 < n) (f : ℕ → ℕ) (C : ℕ → ℝ)
    (z : Fin A.H.length → ℂˣ) (hL : 3 ≤ L) (hr : 1 ≤ A.H.length) (hrn : A.H.length ≤ n)
    (hf : ∑ k ∈ range n, f (k+1) ≤ n) (hD : tailDegree A.first A.second L ≤ f 1)
    (hz : ∀ i, ‖(z i:ℂ)⁻¹‖ ≤ 2) (hz₁ : ‖tracePower z 1‖ ≤ 2*(A.H.length:ℝ))
    (hC : ∀ k, 1 ≤ k → k ≤ n → 0 < omitOnes f (tailDegree A.first A.second L) k →
      Real.exp (1/2) ≤ C k) :
    ‖symPeak ha hb A L n f z‖ ≤
      farFactor A.H.length n (tailDegree A.first A.second L) * farMajor A L n f C z := by
  have hρ : 0 < 1/(n:ℝ) := by positivity
  have hρ' : 1/(n:ℝ) ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (by exact_mod_cast hn : (1:ℝ) ≤ n) |>.trans_eq (div_one 1)
  refine (tc_many_symPeak ha hb A L n hn f z hL hρ hz).trans ?_
  exact far_product_bound hn hrn (norm_nonneg _) (prod_nonneg fun _ _ => by positivity)
    (tc_padded_prod_active (x := fun k => ‖tracePower z k‖)
      hn (Nat.one_le_cast.mpr hr) hρ.le hρ' (fun _ => norm_nonneg _) hC hf hD hz₁)

end Hopkins
