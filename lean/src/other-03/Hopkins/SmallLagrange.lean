import Hopkins.LagrangeSum
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.BigOperators.Intervals
import Hopkins.Contour

/-!
# Interpolation from nodes on equally spaced radii

No condition is imposed on the argument of each node. The difference of
the two radii bounds the distance of each pair of nodes from below.
This controls the Lagrange basis throughout the full disk.
-/
namespace Hopkins
open Finset Polynomial

private theorem lagrange_denominator {i n : ℕ} (hi : i ≤ n) :
    (∏ j ∈ (range (n+1)).erase i, |(i:ℝ)-j|) =
      (i.factorial : ℝ) * ((n-i).factorial : ℝ) := by
  induction n, hi using Nat.le_induction with
  | base =>
    rw [range_succ,erase_insert (not_mem_range_self),Nat.sub_self,Nat.factorial_zero,
      Nat.cast_one,mul_one,← prod_range_add_one_eq_factorial,Nat.cast_prod,
      ← prod_range_reflect (fun j : ℕ => ((j+1:ℕ):ℝ)) i]
    refine prod_congr rfl fun j hj => ?_
    have hji := mem_range.mp hj
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hji.le)),
      ← Nat.cast_sub hji.le,show i-1-j+1 = i-j by omega]
  | succ n hin ih =>
    rw [range_succ,erase_insert_of_ne (show n+1 ≠ i by omega),
      prod_insert (fun h => not_mem_range_self (mem_of_mem_erase h)),ih,
      abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (by omega : i ≤ n+1))),
      ← Nat.cast_sub (by omega : i ≤ n+1),
      show n+1-i = n-i+1 by omega,Nat.factorial_succ,Nat.cast_mul]
    ring

private theorem radial_separation {n : ℕ} {z : ℂ} {r : ℝ} (hr : 0 < r)
    {w : ℕ → ℂ} (hw : ∀ i ≤ n, ‖w i - z‖ = (i:ℝ)*r/n) {i j : ℕ}
    (hi : i ≤ n) (hj : j ≤ n) :
    |(i:ℝ)-j| * r / n ≤ ‖w i - w j‖ := by
  have h := abs_norm_sub_norm_le (w i-z) (w j-z)
  rw [hw i hi,hw j hj,sub_sub_sub_cancel_right,← sub_div,← sub_mul,abs_div,
    abs_mul,abs_of_pos hr,abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ))] at h
  exact h

private theorem radial_den_pos {n : ℕ} (hn : 0 < n) {z : ℂ} {r : ℝ} (hr : 0 < r)
    {w : ℕ → ℂ} (hw : ∀ i ≤ n, ‖w i - z‖ = (i:ℝ)*r/n) {i j : ℕ}
    (hi : i ≤ n) (hj : j ≤ n) (hne : i ≠ j) : 0 < ‖w i - w j‖ := by
  have ha : 0 < |(i:ℝ)-j| := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne : (i:ℝ) ≠ j))
  exact lt_of_lt_of_le (by positivity) (radial_separation hr hw hi hj)

theorem radial_basis_bound {n : ℕ} (hn : 0 < n) {z : ℂ} {r : ℝ} (hr : 0 < r)
    {w : ℕ → ℂ} (hw : ∀ i ≤ n, ‖w i - z‖ = (i:ℝ)*r/n) {i : ℕ}
    (hi : i ≤ n) {x : ℂ} (hx : ‖x-z‖ ≤ r) :
    ‖(Lagrange.basis (range (n+1)) w i).eval x‖ ≤
      (2*(n:ℝ))^n / ((i.factorial:ℝ)*((n-i).factorial:ℝ)) := by
  have hnp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hm : i ∈ range (n+1) := mem_range.mpr (by omega)
  rw [Lagrange.basis,eval_prod,norm_prod]
  calc
    _ ≤ ∏ j ∈ (range (n+1)).erase i, (2*(n:ℝ)) / |(i:ℝ)-j| := by
      apply prod_le_prod (fun j _ => norm_nonneg _)
      intro j hj
      obtain ⟨hne,hj'⟩ := mem_erase.mp hj
      have hjn : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj')
      have hden := radial_den_pos hn hr hw hi hjn hne.symm
      have hsep := radial_separation hr hw hi hjn
      have ha : 0 < |(i:ℝ)-j| := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne.symm : (i:ℝ) ≠ j))
      have hrad : ‖w j - z‖ ≤ r := by
        rw [hw j hjn,div_le_iff₀ hnp,mul_comm r]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjn) hr.le
      have hnum : ‖x - w j‖ ≤ 2*r := by
        have ht := norm_sub_le (x-z) (w j-z)
        rw [sub_sub_sub_cancel_right] at ht
        linarith only [ht,hx,hrad]
      rw [Lagrange.basisDivisor,eval_mul,eval_C,eval_sub,eval_X,eval_C,
        norm_mul,norm_inv,inv_mul_eq_div,div_le_div_iff₀ hden ha]
      have hu := mul_le_mul_of_nonneg_right hnum ha.le
      have hl := (div_le_iff₀ hnp).mp hsep
      linarith only [hu,hl]
    _ = _ := by
      rw [Finset.prod_div_distrib,lagrange_denominator hi,Finset.prod_const,
        card_erase_of_mem hm,card_range,Nat.add_sub_cancel]

theorem radial_interpolation {n : ℕ} (hn : 0 < n) {z : ℂ} {r B : ℝ} (hr : 0 < r)
    (hB : 0 ≤ B) (w : ℕ → ℂ) (hw : ∀ i ≤ n, ‖w i - z‖ = (i:ℝ)*r/n)
    (P : Polynomial ℂ) (hp : P.natDegree ≤ n) (hb : ∀ i ≤ n, ‖P.eval (w i)‖ ≤ B)
    (x : ℂ) (hx : ‖x-z‖ ≤ r) :
    ‖P.eval x‖ ≤ ∑ i ∈ range (n+1),
      B * ((2*(n:ℝ))^n / ((i.factorial:ℝ)*((n-i).factorial:ℝ))) := by
  have hinj : Set.InjOn w (↑(range (n+1))) := by
    intro i hi j hj he
    by_contra hne
    have h := radial_den_pos hn hr hw (Nat.le_of_lt_succ (mem_range.mp hi))
      (Nat.le_of_lt_succ (mem_range.mp hj)) hne
    rw [he,sub_self,norm_zero] at h
    exact lt_irrefl _ h
  have hd : P.degree < ((range (n+1)).card : WithBot ℕ) := by
    rw [card_range]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hp)
  rw [Lagrange.eq_interpolate hinj hd,Lagrange.interpolate_apply,Polynomial.eval_finset_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro i hi
  have hin := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [eval_mul,eval_C,norm_mul]
  exact mul_le_mul (hb i hin) (radial_basis_bound hn hr hw hin hx) (norm_nonneg _) hB

theorem small_lagrange {n : ℕ} (hn : 0 < n) {z : ℂ} {r B : ℝ} (hr : 0 < r)
    (hB : 0 ≤ B) (w : ℕ → ℂ) (hw : ∀ i ≤ n, ‖w i - z‖ = (i:ℝ)*r/n)
    (P : Polynomial ℂ) (hp : P.natDegree ≤ n) (hb : ∀ i ≤ n, ‖P.eval (w i)‖ ≤ B)
    (x : ℂ) (hx : ‖x-z‖ ≤ r) : ‖P.eval x‖ ≤ B*12^n :=
  (radial_interpolation hn hr hB w hw P hp hb x hx).trans (lagrange_sum hn hB)

end Hopkins
