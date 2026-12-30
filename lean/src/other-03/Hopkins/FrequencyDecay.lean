import Hopkins.ExponentialCF

/-!
# Quantitative decay for a finite product of exponential transforms

At least c M²⁰ factors are available, each evaluated at an argument
of size at least d/M⁹. Pairing the square roots leaves twenty blocks.
Bernoulli's inequality in each block supplies a power of M².
-/
namespace Hopkins
open Filter Topology

/-- An explicit constant and degree cutoff, uniform in the number of factors. -/
theorem frequency_decay_bound {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    {M n : ℕ} (hM : 0 < M) (hcut : 80 ≤ c * (M:ℝ)^20)
    (hn : c * (M:ℝ)^20 ≤ n) :
    (1 / Real.sqrt (1+(d/(M:ℝ)^9)^2))^n ≤
      (1/(c*d^2/80))^20 / (M:ℝ)^40 := by
  let t := ⌊c * (M:ℝ)^20 / 40⌋₊
  have hlo : c * (M:ℝ)^20 / 80 ≤ (t:ℝ) := by
    have hu : c * (M:ℝ)^20 / 40 < (t:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hu,hcut]
  have hhi : 2 * (t * 20) ≤ n := by
    have ht : (t:ℝ) ≤ c * (M:ℝ)^20 / 40 := Nat.floor_le (by positivity)
    apply (Nat.cast_le (α := ℝ)).mp
    push_cast
    linarith only [ht,hn]
  let u := (d/(M:ℝ)^9)^2
  have hu : 0 ≤ u := sq_nonneg _
  have hp : (c*d^2/80)*(M:ℝ)^2 ≤ (1+u)^t := by
    calc
      _ = (c * (M:ℝ)^20 / 80) * u := by
        unfold u
        field_simp
        ring
      _ ≤ (t:ℝ) * u := mul_le_mul_of_nonneg_right hlo hu
      _ ≤ 1 + (t:ℝ) * u := le_add_of_nonneg_left zero_le_one
      _ ≤ (1+u)^t := one_add_mul_le_pow (by linarith only [hu]) t
  have hbase : 1 ≤ Real.sqrt (1+u) :=
    Real.one_le_sqrt.mpr (le_add_of_nonneg_right hu)
  have hden := pow_le_pow_right₀ hbase hhi
  rw [pow_mul, Real.sq_sqrt (by positivity), pow_mul] at hden
  have hlow := (pow_le_pow_left₀ (by positivity) hp 20).trans hden
  rw [mul_pow, ← pow_mul, show (2:ℕ) * 20 = 40 from rfl] at hlow
  rw [one_div_pow,one_div_pow, div_div]
  exact one_div_le_one_div_of_le (by positivity) hlow

theorem frequency_decay {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ M : ℕ in atTop, ∀ n : ℕ, c * (M:ℝ)^20 ≤ n →
      (1 / Real.sqrt (1+(d/(M:ℝ)^9)^2))^n ≤ K / (M:ℝ)^40 := by
  refine ⟨(1/(c*d^2/80))^20, by positivity, ?_⟩
  have ht : Tendsto (fun M : ℕ => c * (M:ℝ)^20) atTop atTop :=
    ((tendsto_pow_atTop (by decide : (20:ℕ) ≠ 0)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop hc
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_ge_atTop 80)] with M hp h n hn
  exact frequency_decay_bound hc hd hp h hn

end Hopkins
