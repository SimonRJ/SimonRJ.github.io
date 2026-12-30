import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The total interpolation weight is exactly 4^n n^n/n!, and is at
most 12^n. The estimate holds also at n=0. -/
namespace Hopkins

private theorem exp_one_three : Real.exp 1 ≤ 3 := by
  have h := (abs_le.mp (Real.exp_bound (x:=1) (by norm_num) (n:=2) (by norm_num))).2
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

theorem lagrange_sum_bound (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), (2 * (n:ℝ))^n /
      ((i.factorial : ℝ) * ((n-i).factorial : ℝ))) ≤ 12^n := by
  have hp (k : ℕ) : (0:ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have he (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
      (2 * (n:ℝ))^n / ((i.factorial : ℝ) * ((n-i).factorial : ℝ)) =
        ((2 * (n:ℝ))^n / n.factorial) * (n.choose i:ℝ) := by
    have h : (n.choose i:ℝ) * i.factorial * (n-i).factorial = n.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    rw [div_mul_eq_mul_div, div_eq_div_iff (mul_pos (hp i) (hp _)).ne' (hp _).ne',← h]
    ring
  rw [Finset.sum_congr rfl he,← Finset.mul_sum,← Nat.cast_sum,Nat.sum_range_choose,
    Nat.cast_pow,Nat.cast_ofNat,mul_pow,mul_div_assoc]
  have hm := Real.pow_div_factorial_le_exp (n:ℝ) (Nat.cast_nonneg n) n
  have hx : Real.exp (n:ℝ) ≤ 3^n := by
    rw [← mul_one (n:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le exp_one_three n
  calc
    _ ≤ 2^n * (3:ℝ)^n * 2^n := by gcongr; exact hm.trans hx
    _ = 12^n := by rw [← mul_pow,← mul_pow]; norm_num

theorem lagrange_sum {n : ℕ} (hn : 0 < n) {B : ℝ} (hB : 0 ≤ B) :
    (∑ i ∈ Finset.range (n+1),
      B * ((2*(n:ℝ))^n / ((i.factorial:ℝ)*((n-i).factorial:ℝ)))) ≤ B*12^n := by
  rw [← Finset.mul_sum]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact mul_le_mul_of_nonneg_left (lagrange_sum_bound (m+1)) hB

end Hopkins
