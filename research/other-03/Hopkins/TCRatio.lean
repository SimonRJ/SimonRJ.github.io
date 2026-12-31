import Hopkins.TCPower
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Uniform reciprocal estimates for active core power sums

A small ratio of the total centred variance to each active trace norm
permits an arbitrarily small increase of the base used to bound powers.
No upper cutoff or division by the trace is required in the conclusion.
-/
namespace Hopkins
open Finset

theorem tc_power_envelope {b B : ℝ} (hb : 1 ≤ b) (hB : b < B) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, (k:ℝ)^m * b^k ≤ C * B^k := by
  have hp := zero_lt_one.trans_le hb
  have hp' := hp.trans hB
  have hs := summable_pow_mul_geometric_of_norm_lt_one m
    (show ‖b / B‖ < 1 by
      rw [Real.norm_eq_abs,abs_of_pos (div_pos hp hp')]
      exact (div_lt_one hp').mpr hB)
  let f (k : ℕ) := (k:ℝ)^m * (b/B)^k
  have hf : ∀ k, 0 ≤ f k := fun _ => by unfold f; positivity
  have hm : 0 ≤ ∑' k, f k := tsum_nonneg hf
  refine ⟨1 + ∑' k, f k,by positivity,fun k => ?_⟩
  have h : f k ≤ ∑' j, f j := hs.le_tsum k (fun j _ => hf j)
  rw [← div_le_iff₀ (by positivity : 0 < B^k),mul_div_assoc,← div_pow]
  exact h.trans (le_add_of_nonneg_left zero_le_one)

private theorem tc_ratio_aux {b B C η : ℝ} (hb : 1 ≤ b) (hB : b < B)
    (hc : 0 < C) (henv : ∀ k : ℕ, (k:ℝ)^2 * b^k ≤ C * B^k)
    {d : ℕ} {y : Fin d → ℂˣ}
    (hy : ∀ i, ‖(y i:ℂ)‖ ≤ b) (hm : tracePower y 1 = (d:ℂ)) (k : ℕ)
    (hv : (∑ i, ‖(y i:ℂ)-1‖^2) ≤ η * ‖tracePower y k‖) :
    (d:ℝ) ≤ (1 + C*η) * B^k * ‖tracePower y k‖ := by
  have hp := zero_lt_one.trans_le hb
  have hp' := hp.trans hB
  have ht := tc_trace_bound hb hy hm k
  have htr := ht.trans (mul_le_mul (henv k) hv (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    (by positivity))
  have normd : (d:ℝ) ≤ ‖tracePower y k‖ + ‖tracePower y k - (d:ℂ)‖ := by
    simpa only [sub_sub_cancel,Complex.norm_natCast] using
      norm_sub_le (tracePower y k) (tracePower y k - (d:ℂ))
  have hbase := le_mul_of_one_le_left (norm_nonneg (tracePower y k)) (one_le_pow₀ (hb.trans hB.le) (n:=k))
  exact (normd.trans (add_le_add hbase htr)).trans_eq (by ring)

theorem tc_ratio {b B : ℝ} (hb : 1 ≤ b) (hB : b < B) :
    ∃ η : ℝ, 0 < η ∧ ∀ {d : ℕ} {y : Fin d → ℂˣ}, (∀ i, ‖(y i:ℂ)‖ ≤ b) →
      tracePower y 1 = (d:ℂ) → ∀ k : ℕ, (∑ i, ‖(y i:ℂ)-1‖^2) ≤ η * ‖tracePower y k‖ →
      (d:ℝ) ≤ 2 * B^k * ‖tracePower y k‖ := by
  obtain ⟨C,hC,hc⟩ := tc_power_envelope hb hB 2
  refine ⟨C⁻¹,inv_pos.mpr hC,?_⟩
  intro d y hy hm k hv
  have ht := tc_ratio_aux hb hB hC hc hy hm k hv
  rwa [mul_inv_cancel₀ hC.ne',one_add_one_eq_two] at ht

theorem tc_ratio_uniform {b B η : ℝ} (hb : 1 ≤ b) (hB : b < B) (hη : 0 ≤ η) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {d : ℕ} {y : Fin d → ℂˣ}, (∀ i, ‖(y i:ℂ)‖ ≤ b) →
      tracePower y 1 = (d:ℂ) → ∀ k : ℕ, (∑ i, ‖(y i:ℂ)-1‖^2) ≤ η * ‖tracePower y k‖ →
      (d:ℝ) ≤ A * B^k * ‖tracePower y k‖ := by
  obtain ⟨C,hC,hc⟩ := tc_power_envelope hb hB 2
  exact ⟨1+C*η,le_add_of_nonneg_right (by positivity),fun hy hm k hv =>
    tc_ratio_aux hb hB hC hc hy hm k hv⟩

end Hopkins
