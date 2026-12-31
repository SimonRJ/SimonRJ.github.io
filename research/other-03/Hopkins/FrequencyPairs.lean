import Hopkins.FrequencyGrid

/-! A disjoint choice of frequencies with large real phase.
The original interval lies strictly between N and 2N. Its double
therefore never collides with an unchanged index. -/
namespace Hopkins
open Set

theorem frequency_double {ζ : ℂ} (hz : ‖ζ‖ = 1) (k : ℕ)
    (h : ¬ (1/2:ℝ) ≤ |(ζ^k).re|) : (1/2:ℝ) ≤ |(ζ^(2*k)).re| := by
  have h1 := Complex.sq_norm_sub_sq_re (ζ ^ k)
  rw [norm_pow,hz,one_pow,one_pow] at h1
  have h2 := abs_lt.mp (lt_of_not_ge h)
  rw [two_mul,pow_add,Complex.mul_re]
  refine le_trans ?_ (neg_le_abs _)
  nlinarith [mul_pos (sub_pos.mpr h2.1) (sub_pos.mpr h2.2)]

theorem frequency_pairs {c : ℝ} (hc : 0 < c) {N : ℕ} (hN : 2 ≤ c*N)
    {a b : ℝ} (ha : 1 < a) (hb : b < 2) (hl : c ≤ b-a) {ζ : ℂ} (hz : ‖ζ‖ = 1) :
    ∃ s : Finset ℕ, c/2*N ≤ (s.card : ℝ) ∧ ∀ k ∈ s, N ≤ k ∧ k ≤ 4*N ∧
      (1/2:ℝ) ≤ |(ζ^k).re| ∧ (((k:ℝ)/N ∈ Icc a b) ∨ ((k:ℝ)/N/2 ∈ Icc a b)) := by
  have hp : 0 < (N:ℝ) := by
    by_contra! hn
    linarith only [hN,mul_nonpos_of_nonneg_of_nonpos hc.le hn]
  let lo := ⌈a*N⌉₊
  let hi := ⌈b*N⌉₊
  let I := Finset.Ico lo hi
  have hr : c/2*N ≤ (hi:ℝ) - lo := by
    have h1 : (lo:ℝ) < a*N + 1 := Nat.ceil_lt_add_one
      (mul_nonneg (zero_lt_one.trans ha).le hp.le)
    have h2 : b*N ≤ (hi:ℝ) := Nat.le_ceil _
    linarith only [h1,h2,hN,mul_le_mul_of_nonneg_right hl hp.le]
  have hlo : lo ≤ hi := by
    exact Nat.cast_le (α := ℝ) |>.mp (sub_nonneg.mp ((show 0 ≤ c/2*N by positivity).trans hr))
  have hcard : c/2*N ≤ (I.card:ℝ) := by
    rw [show I = Finset.Ico lo hi from rfl,Nat.card_Ico,Nat.cast_sub hlo]
    exact hr
  have hvalu (k : ℕ) (hk : k ∈ I) : N < k ∧ k < 2*N ∧ (k:ℝ)/N ∈ Icc a b := by
    obtain ⟨hkl,hku⟩ := Finset.mem_Ico.mp hk
    have h1 : a*N ≤ (k:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hkl)
    have h2 : (k:ℝ) < b*N := Nat.lt_ceil.mp hku
    have hx : (N:ℝ) < k := by linarith only [h1,mul_lt_mul_of_pos_right ha hp]
    have hy : (k:ℝ) < 2*N := h2.trans (mul_lt_mul_of_pos_right hb hp)
    exact ⟨by exact_mod_cast hx, by exact_mod_cast hy,
      (le_div_iff₀ hp).mpr h1, (div_le_iff₀ hp).mpr h2.le⟩
  let pick (k : ℕ) := if (1/2:ℝ) ≤ |(ζ^k).re| then k else 2*k
  have hinj : InjOn pick ↑I := by
    intro i hi j hj h
    obtain ⟨hi1,hi2,_⟩ := hvalu i hi
    obtain ⟨hj1,hj2,_⟩ := hvalu j hj
    unfold pick at h
    split_ifs at h <;> omega
  refine ⟨I.image pick,by rwa [Finset.card_image_of_injOn hinj],?_⟩
  intro k hk
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨hi1,hi2,hv⟩ := hvalu i hi
  unfold pick
  split
  · next he => exact ⟨hi1.le,by omega,he,Or.inl hv⟩
  · next he =>
    refine ⟨by omega,by omega,frequency_double hz i he,Or.inr ?_⟩
    rw [Nat.cast_mul,Nat.cast_ofNat,show (2:ℝ)*i / N / 2 = i / (N:ℝ) by ring]
    exact hv

end Hopkins
