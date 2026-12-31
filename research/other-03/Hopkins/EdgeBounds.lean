import Hopkins.Endpoint
import Mathlib.Tactic.FieldSimp

/-!
# Uniform bounds for radial increments at the real endpoints

Bernoulli's inequality controls each weight, a middle block gives a
variance floor, and a telescoping reciprocal bound controls the tail.
-/
namespace Hopkins
open Filter Finset

variable {η : ℝ} {m k : ℕ}

private theorem edge_base (hm : 0 < m) : 0 ≤ 1 - 1/(m:ℝ)^2 ∧ 1 - 1/(m:ℝ)^2 ≤ 1 := by
  have h : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have h' : 1 ≤ (m:ℝ)^2 := one_le_pow₀ h
  exact ⟨sub_nonneg.mpr ((one_div_le_one_div_of_le zero_lt_one h').trans_eq (by norm_num)),
    sub_le_self _ (by positivity)⟩

theorem edge_abs (hη : |η| = 1) (hm : 0 < m) (k : ℕ) :
    |edgeWeight η m k| = (1 - (1 - 1/(m:ℝ)^2)^k) * m / k := by
  have h := edge_base hm
  have hp := pow_le_one₀ h.1 h.2 (n := k)
  rw [edgeWeight,abs_div,abs_mul,abs_mul,abs_pow,hη,one_pow,one_mul,
    abs_of_nonpos (sub_nonpos.mpr hp),neg_sub,abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (Nat.cast_nonneg _)]

theorem edge_bound (hη : |η| = 1) (hm : 0 < m) (k : ℕ) :
    |edgeWeight η m k| ≤ 1/(m:ℝ) := by
  rw [edge_abs hη hm]
  by_cases hk : k = 0
  · rw [hk,Nat.cast_zero,div_zero]
    positivity
  have h := one_add_mul_le_pow
    (show -2 ≤ -(1/(m:ℝ)^2) by linarith only [(edge_base hm).1]) k
  rw [← sub_eq_add_neg] at h
  have hl : 1 - (1 - 1/(m:ℝ)^2)^k ≤ k * (1/(m:ℝ)^2) := by linarith only [h]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg m))
    (Nat.cast_nonneg k)).trans_eq
  have hk' := Nat.pos_of_ne_zero hk
  field_simp
  ring

theorem edge_bound_tail (hη : |η| = 1) (hm : 0 < m) (k : ℕ) :
    |edgeWeight η m k| ≤ (m:ℝ)/k := by
  rw [edge_abs hη hm]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) (sub_le_self _ (pow_nonneg (edge_base hm).1 _))

theorem edge_bound_middle (hη : |η| = 1) (hm : 0 < m) (hk : k ∈ Ico (m^2) (2*m^2)) :
    1/(4*(m:ℝ)) ≤ |edgeWeight η m k| := by
  let u := 1/(m:ℝ)^2
  have hu : 0 < u := by unfold u; positivity
  have hk' : 0 < k := (pow_pos hm 2).trans_le (mem_Ico.mp hk).1
  have h₁ : 2 ≤ (1+u)^k := by
    apply le_trans _ (one_add_mul_le_pow (show -2 ≤ u by linarith only [hu]) k)
    have hs : (m:ℝ)^2 ≤ k := by exact_mod_cast (mem_Ico.mp hk).1
    have hp : (m:ℝ)^2 * u = 1 := by unfold u; field_simp
    linarith only [mul_le_mul_of_nonneg_right hs hu.le, hp]
  have hn : 0 ≤ 1-u := (edge_base hm).1
  have h₂ : (1-u)^k ≤ 1/2 := by
    have hs := mul_le_mul_of_nonneg_right h₁ (pow_nonneg hn k)
    rw [← mul_pow] at hs
    have hl : ((1+u)*(1-u))^k ≤ 1 :=
      pow_le_one₀ (mul_nonneg (by positivity) hn) (by nlinarith [sq_nonneg u])
    linarith only [hs,hl]
  have h₃ : (k:ℝ) ≤ 2*(m:ℝ)^2 := by exact_mod_cast (mem_Ico.mp hk).2.le
  rw [edge_abs hη hm]
  apply le_trans _ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show (1:ℝ)/2 ≤ 1-(1-u)^k by linarith only [h₂]) (Nat.cast_nonneg m)) (Nat.cast_nonneg k))
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h₃]

private theorem edge_telescope (hη : |η| = 1) (hm : 0 < m) (hk : 0 < k) :
    (edgeWeight η m k)^2 ≤
      -(2*(m:ℝ)^2 / ((k+1:ℕ):ℝ)) - -(2*(m:ℝ)^2 / k) := by
  have hu := edge_bound_tail hη hm k
  apply le_trans (sq_le_sq.mpr (hu.trans (le_abs_self _)))
  rw [Nat.cast_add,Nat.cast_one]
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hk' (by positivity : 0 ≤ (m:ℝ)^2*k)]

theorem edge_sum_lower (hη : |η| = 1) (hm : 0 < m) {t b : ℕ}
    (ht : t ≤ m^2) (hb : 2*m^2 ≤ b) :
    1/16 ≤ ∑ k ∈ Ico t b, (edgeWeight η m k)^2 := by
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico ht hb)
    (f := fun k => (edgeWeight η m k)^2) (fun _ _ _ => sq_nonneg _))
  apply le_trans _ (sum_le_sum (s := Ico (m^2) (2*m^2))
    (f := fun _ => (1/(4*(m:ℝ)))^2)
    (fun k hk => sq_le_sq.mpr (by
      rw [abs_of_nonneg (show 0 ≤ 1/(4*(m:ℝ)) by positivity)]
      exact edge_bound_middle hη hm hk)))
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico,show 2*m^2-m^2 = m^2 by omega,Nat.cast_pow]
  field_simp
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

theorem edge_sum_upper (hη : |η| = 1) (hm : 0 < m) {t b : ℕ} (hb : m^2 ≤ b) :
    (∑ k ∈ Ico t b, (edgeWeight η m k)^2) ≤ 3 := by
  apply le_trans (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico (Nat.zero_le t) le_rfl)
    (f := fun k => (edgeWeight η m k)^2) (fun _ _ _ => sq_nonneg _))
  rw [← sum_Ico_consecutive _ (Nat.zero_le (m^2)) hb]
  have lo : (∑ k ∈ Ico 0 (m^2), (edgeWeight η m k)^2) ≤ 1 := by
    apply le_trans (sum_le_sum (g := fun _ => (1/(m:ℝ))^2) (fun k _ =>
      sq_le_sq.mpr ((edge_bound hη hm k).trans (le_abs_self _))))
    rw [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.sub_zero,Nat.cast_pow]
    field_simp
  have hi : (∑ k ∈ Ico (m^2) b, (edgeWeight η m k)^2) ≤ 2 := by
    let F := fun k : ℕ => -(2*(m:ℝ)^2 / k)
    apply le_trans (sum_le_sum (g := fun k => F (k+1) - F k)
      (fun _ hk => edge_telescope hη hm ((pow_pos hm 2).trans_le (mem_Ico.mp hk).1)))
    rw [sum_Ico_sub F hb]
    have e : F (m^2) = -2 := by unfold F; rw [Nat.cast_pow]; field_simp
    have hn : F b ≤ 0 := by unfold F; apply neg_nonpos.mpr; positivity
    linarith only [e,hn]
  linarith only [lo,hi]

theorem edge_weight_bounds (hη : |η| = 1) :
    ∀ᶠ t : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      let s := Finset.Ico t ((2^N)^4)
      let a := edgeWeight η (t^4)
      (∀ k ∈ s, |a k| ≤ 1/4) ∧ (1/128 ≤ ∑ k ∈ s, (a k)^2) ∧ (∑ k ∈ s, (a k)^2) ≤ 4 := by
  filter_upwards [eventually_ge_atTop (4:ℕ)] with t ht
  have hp : 0 < t := by omega
  have ht' : t ≤ t^4 := Nat.le_self_pow (by decide) t
  have hm : 0 < t^4 := pow_pos hp 4
  have hcut : t ≤ (t^4)^2 := ht'.trans (Nat.le_self_pow (by decide) _)
  have hn : ∀ᶠ N : ℕ in atTop, 2*(t^4)^2 ≤ 2^N :=
    (eventually_ge_atTop (2*(t^4)^2)).mono fun N h => h.trans (Nat.lt_two_pow_self).le
  filter_upwards [hn] with N hN
  have hb : 2*(t^4)^2 ≤ (2^N)^4 := hN.trans (Nat.le_self_pow (by decide) _)
  refine ⟨fun k _ => (edge_bound hη hm k).trans
    (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast ht.trans ht')),?_,?_⟩
  · exact le_trans (by norm_num) (edge_sum_lower hη hm hcut hb)
  · exact (edge_sum_upper hη hm (by omega : (t^4)^2 ≤ (2^N)^4)).trans (by norm_num)

end Hopkins
