import Hopkins.Coupling
import Hopkins.EightFactors
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Exact main term for the trace correction

The logarithm of each unit-disk factor is the infinite portion of the
column phase. Finite support accounts for the remaining linear term
and the entire square of the eight-variable trace.
-/
noncomputable section
namespace Hopkins
open Finset

private theorem tc_sum_range {n : ℕ} {a : ℕ → ℂ} (h0 : a 0 = 0)
    (hf : ∀ k, n < k → a k = 0) :
    HasSum a (∑ k ∈ range n, a (k+1)) := by
  have hs := hasSum_sum_of_ne_finset_zero (s := range (n+1)) (f := a)
    (fun k hk => hf k (Nat.le_of_not_gt (fun h => hk (mem_range.mpr h))))
  rwa [sum_range_succ',h0,add_zero] at hs

theorem tc_column_phase {n : ℕ} {f : ℕ → ℕ} (hf : ∀ k, n < k → f k = 0)
    {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ‖z‖ < 1) :
    (r:ℂ)*columnPhase f r z = (r:ℂ)*Complex.log (1-z) +
      ∑ k ∈ range n, (f (k+1):ℂ) * (z^(k+1)/(r:ℂ)) := by
  let a (k : ℕ) := (columnCouplingCoeff f r k : ℂ)*z^k
  have hs : HasSum a (∑ k ∈ range n, a (k+1)) := by
    apply tc_sum_range
    · simp [a,columnCouplingCoeff_eq]
    · intro k hk
      simp [a,columnCouplingCoeff_eq,hf k hk]
  have hs' : HasSum (fun k => (columnCoeff f r k : ℂ)*z^k)
      ((∑ k ∈ range n, a (k+1)) - -Complex.log (1-z)) := by
    apply (hs.sub (Complex.hasSum_taylorSeries_neg_log hz)).congr_fun
    intro k
    simp only [a,columnCouplingCoeff,Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_one,
      Complex.ofReal_natCast]
    ring
  rw [columnPhase,phaseSeries,hs'.tsum_eq,sub_neg_eq_add,add_comm,mul_add,
    mul_sum,add_right_inj]
  apply sum_congr rfl
  intro k _
  have hr' := Complex.ofReal_ne_zero.mpr hr.ne'
  simp only [a,columnCouplingCoeff_eq,Nat.succ_ne_zero,if_false,
    Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_pow]
  field_simp
  ring

theorem tc_column_coupling {n : ℕ} {f : ℕ → ℕ} (hf : ∀ k, n < k → f k = 0)
    (r : ℝ) (w : Fin 8 → ℂˣ) :
    columnCoupling f r (fun i => (w i:ℂ)) =
      -(∑ k ∈ range n, (f (k+1):ℂ)*((tracePower w (k+1)/(r:ℂ))^2/2)) := by
  let a (k : ℕ) := (columnCouplingCoeff f r k : ℂ)*couplingKernel k (fun i => (w i:ℂ))
  have hs : HasSum a (∑ k ∈ range n, a (k+1)) := by
    apply tc_sum_range
    · simp [a,columnCouplingCoeff_eq]
    · intro k hk
      simp [a,columnCouplingCoeff_eq,hf k hk]
  change ∑' k, a k = _
  rw [hs.tsum_eq,← sum_neg_distrib]
  apply sum_congr rfl
  intro k _
  simp only [a,columnCouplingCoeff_eq,Nat.succ_ne_zero,if_false,
    Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_pow,tracePower,couplingKernel,div_pow]
  ring

theorem tc_phase {n : ℕ} {f : ℕ → ℕ} (hf : ∀ k, n < k → f k = 0)
    {r : ℝ} (hr : 0 < r) {w : Fin 8 → ℂˣ} (hw : ∀ i, ‖(w i:ℂ)‖ < 1) :
    (∑ i, (r:ℂ)*columnPhase f r (w i)) + columnCoupling f r (fun i => (w i:ℂ)) =
      (∑ i, (r:ℂ)*Complex.log (1-(w i:ℂ))) +
      ∑ k ∈ range n, (f (k+1):ℂ)*(tracePower w (k+1)/(r:ℂ) - (tracePower w (k+1)/(r:ℂ))^2/2) := by
  simp_rw [fun i => tc_column_phase hf hr (hw i)]
  rw [tc_column_coupling hf, sum_add_distrib,add_assoc,add_right_inj,sum_comm,
    ← sub_eq_add_neg,← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  rw [mul_sub,tracePower,sum_div,mul_sum]

end Hopkins
