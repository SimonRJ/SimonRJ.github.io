import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify

/-!
# Balanced saddle assignments in Section 13

A subset of the 2m row labels records the variables at the upper saddle.
We isolate the finite asymptotic argument after the local integrals have
been estimated. The hypotheses below are termwise limits or eventual bounds.
The real terms may be the real parts of local integrals. The common multiplier
can absorb the inverse of the exponential scale. The analytic estimates
producing these inputs remain separate obligations.
-/

namespace Hopkins
open Finset Filter Topology

/-- The exponent in the denominator of the local Gaussian factor. -/
def saddlePower (m k : ℕ) : ℕ := (k ^ 2 + (2 * m - k) ^ 2) / 2

/-- Doubled powers avoid truncation by natural number division. The sum of
the two natural differences is the absolute difference of k and m. -/
theorem saddle_power_double {m k : ℕ} (hk : k ≤ 2 * m) :
    k ^ 2 + (2 * m - k) ^ 2 = 2 * (m ^ 2 + ((k - m) + (m - k)) ^ 2) := by
  rcases le_total k m with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add]
    zify [hk, h]
    ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero]
    zify [hk, h]
    ring

theorem saddle_power_eq {m k : ℕ} (hk : k ≤ 2 * m) :
    saddlePower m k = m ^ 2 + ((k - m) + (m - k)) ^ 2 := by
  rw [saddlePower, saddle_power_double hk, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

theorem saddle_power_min {m k : ℕ} (hk : k ≤ 2 * m) : m ^ 2 ≤ saddlePower m k := by
  rw [saddle_power_eq hk]
  exact Nat.le_add_right _ _

theorem saddle_power_gap {m k : ℕ} (hk : k ≤ 2 * m) (hne : k ≠ m) :
    m ^ 2 + 1 ≤ saddlePower m k := by
  have hp : 0 < (k - m) + (m - k) := by omega
  rw [saddle_power_eq hk]
  exact Nat.add_le_add_left (Nat.pow_pos hp) _

theorem saddle_power_min_iff {m k : ℕ} (hk : k ≤ 2 * m) :
    saddlePower m k = m ^ 2 ↔ k = m := by
  constructor
  · intro h
    by_contra hne
    have := saddle_power_gap hk hne
    omega
  · rintro rfl
    simp [saddle_power_eq hk]

/-- One extra power in the denominator gives the uniform C/r comparison. -/
theorem power_gap_bound {x r C : ℝ} {b p : ℕ} (hr : 1 ≤ r) (hp : b < p)
    (h : |x * r ^ p| ≤ C) : |x * r ^ b| ≤ C / r := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  apply (le_div_iff₀ hr0).mpr
  rw [abs_mul, abs_of_pos (pow_pos hr0 b), mul_assoc, ← pow_succ]
  rw [abs_mul, abs_of_pos (pow_pos hr0 p)] at h
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hp) (abs_nonneg x)).trans h

/-- Each unbalanced contribution tends to zero after multiplication by the
balanced power. Its own scaled coefficient need only be bounded. -/
theorem power_gap_tendsto {r x : ℕ → ℝ} {b p : ℕ} (hr : Tendsto r atTop atTop)
    (hp : b < p) (h : ∃ C : ℝ, ∀ᶠ n in atTop, |x n * r n ^ p| ≤ C) :
    Tendsto (fun n => x n * r n ^ b) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := h
  have hu : Tendsto (fun n => C / r n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hr
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall fun _ => abs_nonneg _
  · filter_upwards [hr.eventually (eventually_ge_atTop 1), hC] with n hn hcn
    exact power_gap_bound hn hp hcn

/-- A finite family with arbitrary index set. Terms at the minimum exponent
may have different limits. The bounds may depend on the assignment. -/
theorem leading_power_sum {ι : Type*} (s : Finset ι) (p : ι → ℕ) (b : ℕ)
    (T : ι → ℕ → ℝ) (A : ι → ℝ) (scale r : ℕ → ℝ)
    (hr : Tendsto r atTop atTop)
    (hmin : ∀ i ∈ s, b ≤ p i)
    (hmain : ∀ i ∈ s, p i = b →
      Tendsto (fun n => T i n * scale n * r n ^ b) atTop (𝓝 (A i)))
    (hrest : ∀ i ∈ s, b < p i →
      ∃ C : ℝ, ∀ᶠ n in atTop, |T i n * scale n * r n ^ p i| ≤ C) :
    Tendsto (fun n => (∑ i ∈ s, T i n) * scale n * r n ^ b)
      atTop (𝓝 (∑ i ∈ s.filter (fun i => p i = b), A i)) := by
  simp only [Finset.sum_mul, Finset.sum_filter]
  apply tendsto_finset_sum
  intro i hi
  by_cases h : p i = b
  · rw [if_pos h]
    exact hmain i hi h
  · rw [if_neg h]
    have hlt := (hmin i hi).lt_of_ne (Ne.symm h)
    exact power_gap_tendsto (x := fun n => T i n * scale n) hr hlt (hrest i hi hlt)

/-- For several conjugate pairs the powers add. Equality requires balance
in every cluster, so one imbalance always loses a full power. -/
theorem saddle_power_clusters {ι : Type*} (J : Finset ι) (m k : ι → ℕ)
    (hk : ∀ j ∈ J, k j ≤ 2 * m j) :
    (∑ j ∈ J, (m j) ^ 2) ≤ (∑ j ∈ J, saddlePower (m j) (k j)) ∧
    ((∑ j ∈ J, saddlePower (m j) (k j)) = (∑ j ∈ J, (m j) ^ 2) ↔
      ∀ j ∈ J, k j = m j) := by
  have hle : ∀ j ∈ J, (m j) ^ 2 ≤ saddlePower (m j) (k j) :=
    fun j hj => saddle_power_min (hk j hj)
  refine ⟨sum_le_sum hle, ?_⟩
  rw [eq_comm, sum_eq_sum_iff_of_le hle]
  exact forall_congr' fun j => forall_congr' fun hj =>
    eq_comm.trans (saddle_power_min_iff (hk j hj))

/-- An additional real remainder can represent arcs away from the saddles.
The conclusion states a strict common sign, expressed by a positive product. -/
theorem eventual_leading_sign {F R scale r : ℕ → ℝ} {b : ℕ} {A c : ℝ}
    (hr : Tendsto r atTop atTop) (hs : ∀ᶠ n in atTop, 0 < scale n)
    (hF : Tendsto (fun n => F n * scale n * r n ^ b) atTop (𝓝 A))
    (hR : Tendsto (fun n => R n * scale n * r n ^ b) atTop (𝓝 0))
    (hc : 0 < A * c) :
    ∀ᶠ n in atTop, 0 < (F n + R n) * c := by
  have ht := (hF.add hR).mul_const c
  rw [add_zero] at ht
  filter_upwards [hs, hr.eventually (eventually_gt_atTop 0),
    ht.eventually_const_lt hc] with n hsn hrn hn
  apply pos_of_mul_pos_left (b := scale n * r n ^ b) _ (mul_pos hsn (pow_pos hrn b)).le
  convert hn using 1
  ring

/-- All assignments attaining the leading power are precisely the m-element
subsets. This counts labelled saddle choices before the permutation average. -/
theorem balanced_assignments (m : ℕ) :
    ((range (2 * m)).powerset.filter (fun S => saddlePower m S.card = m ^ 2)) =
      powersetCard m (range (2 * m)) := by
  rw [powersetCard_eq_filter]
  apply filter_congr
  intro S hS
  apply saddle_power_min_iff
  simpa using card_le_card (mem_powerset.mp hS)

/-- The binomial multiplicity and the permutation average give 1/(m!)². -/
theorem balanced_factorial (m : ℕ) :
    ((2 * m).choose m : ℝ) / (Nat.factorial (2 * m) : ℝ) =
      1 / (Nat.factorial m : ℝ) ^ 2 := by
  have hm : m ≤ 2 * m := by omega
  have he := Nat.choose_mul_factorial_mul_factorial hm
  rw [show 2 * m - m = m by omega] at he
  have hf (j : ℕ) : 0 < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
  apply (div_eq_div_iff (hf _).ne' (pow_pos (hf _) 2).ne').mpr
  rw [one_mul, pow_two, ← mul_assoc]
  exact_mod_cast he

/-- The exact local leading coefficient is the common balanced limit times
the number of assignments. No limit is required for an unbalanced amplitude
at its own power. -/
theorem cluster_sum_tendsto (m : ℕ) (T : Finset ℕ → ℕ → ℝ)
    (scale r : ℕ → ℝ) (c : ℝ) (hr : Tendsto r atTop atTop)
    (hmain : ∀ S ⊆ range (2 * m), S.card = m →
      Tendsto (fun n => T S n * scale n * r n ^ (m ^ 2)) atTop (𝓝 c))
    (hrest : ∀ S ⊆ range (2 * m), S.card ≠ m →
      ∃ C : ℝ, ∀ᶠ n in atTop, |T S n * scale n * r n ^ saddlePower m S.card| ≤ C) :
    Tendsto (fun n => (∑ S ∈ (range (2 * m)).powerset, T S n) *
      scale n * r n ^ (m ^ 2)) atTop (𝓝 (((2 * m).choose m : ℝ) * c)) := by
  have hk (S : Finset ℕ) (hS : S ∈ (range (2 * m)).powerset) : S.card ≤ 2 * m := by
    simpa using card_le_card (mem_powerset.mp hS)
  have h := leading_power_sum (range (2 * m)).powerset
    (fun S => saddlePower m S.card) (m ^ 2) T (fun _ => c) scale r hr
    (fun S hS => saddle_power_min (hk S hS))
    (fun S hS h => hmain S (mem_powerset.mp hS) ((saddle_power_min_iff (hk S hS)).mp h))
    (fun S hS h => hrest S (mem_powerset.mp hS)
      (fun he => h.ne' ((saddle_power_min_iff (hk S hS)).mpr he)))
  rw [balanced_assignments, sum_const, card_powersetCard, card_range, nsmul_eq_mul] at h
  exact h

/-- A nonzero common balanced coefficient fixes the eventual sign of the
full real sum, including a negligible remainder. -/
theorem cluster_sum_sign (m : ℕ) (T : Finset ℕ → ℕ → ℝ)
    (R scale r : ℕ → ℝ) (c : ℝ) (hc : c ≠ 0)
    (hr : Tendsto r atTop atTop) (hs : ∀ᶠ n in atTop, 0 < scale n)
    (hmain : ∀ S ⊆ range (2 * m), S.card = m →
      Tendsto (fun n => T S n * scale n * r n ^ (m ^ 2)) atTop (𝓝 c))
    (hrest : ∀ S ⊆ range (2 * m), S.card ≠ m →
      ∃ C : ℝ, ∀ᶠ n in atTop, |T S n * scale n * r n ^ saddlePower m S.card| ≤ C)
    (hR : Tendsto (fun n => R n * scale n * r n ^ (m ^ 2)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, 0 < ((∑ S ∈ (range (2 * m)).powerset, T S n) + R n) * c := by
  refine eventual_leading_sign (F := fun n => ∑ S ∈ (range (2 * m)).powerset, T S n)
    hr hs (cluster_sum_tendsto m T scale r c hr hmain hrest) hR ?_
  rw [mul_assoc, ← pow_two]
  exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (sq_pos_of_ne_zero hc)

/-- Joint version for a finite family J of conjugate pairs. Each index in s
labels an assignment. Its upper occupation in cluster j is k i j. At least one
jointly balanced assignment must be present. The other assignments may have
oscillating signs and independent bounds. -/
theorem joint_cluster_sum_sign {ι κ : Type*} (s : Finset ι) (J : Finset κ)
    (m : κ → ℕ) (k : ι → κ → ℕ) (T : ι → ℕ → ℝ) (R scale r : ℕ → ℝ)
    (c : ℝ) (hc : c ≠ 0)
    (hk : ∀ i ∈ s, ∀ j ∈ J, k i j ≤ 2 * m j)
    (hex : ∃ i ∈ s, ∀ j ∈ J, k i j = m j)
    (hr : Tendsto r atTop atTop) (hs : ∀ᶠ n in atTop, 0 < scale n)
    (hmain : ∀ i ∈ s, (∀ j ∈ J, k i j = m j) →
      Tendsto (fun n => T i n * scale n * r n ^ (∑ j ∈ J, (m j) ^ 2)) atTop (𝓝 c))
    (hrest : ∀ i ∈ s, (∃ j ∈ J, k i j ≠ m j) →
      ∃ C : ℝ, ∀ᶠ n in atTop,
        |T i n * scale n * r n ^ (∑ j ∈ J, saddlePower (m j) (k i j))| ≤ C)
    (hR : Tendsto (fun n => R n * scale n * r n ^ (∑ j ∈ J, (m j) ^ 2)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, 0 < ((∑ i ∈ s, T i n) + R n) * c := by
  let b := ∑ j ∈ J, (m j) ^ 2
  let p (i : ι) := ∑ j ∈ J, saddlePower (m j) (k i j)
  have hpow (i : ι) (hi : i ∈ s) :
      b ≤ p i ∧ (p i = b ↔ ∀ j ∈ J, k i j = m j) :=
    saddle_power_clusters J m (k i) (hk i hi)
  have h := leading_power_sum s p b T (fun _ => c) scale r hr
    (fun i hi => (hpow i hi).1)
    (fun i hi he => hmain i hi ((hpow i hi).2.mp he))
    (fun i hi hlt => hrest i hi (by
      by_contra! hbal
      exact hlt.ne' ((hpow i hi).2.mpr hbal)))
  rw [sum_const, nsmul_eq_mul] at h
  obtain ⟨i, hi, hbal⟩ := hex
  have hcount : 0 < (s.filter (fun a => p a = b)).card :=
    card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, (hpow i hi).2.mpr hbal⟩⟩
  refine eventual_leading_sign (F := fun n => ∑ i ∈ s, T i n) hr hs h hR ?_
  rw [mul_assoc, ← pow_two]
  exact mul_pos (Nat.cast_pos.mpr hcount) (sq_pos_of_ne_zero hc)

/-- Choices of upper-saddle occurrences for the two- and six-row clusters. -/
def twoSixAssignments : Finset (Finset ℕ × Finset ℕ) :=
  (range 2).powerset ×ˢ (range 6).powerset

def twoSixBalanced (i : Finset ℕ × Finset ℕ) : Prop :=
  i.1.card = 1 ∧ i.2.card = 3

def twoSixPower (i : Finset ℕ × Finset ℕ) : ℕ :=
  saddlePower 1 i.1.card + saddlePower 3 i.2.card

theorem two_six_power {i : Finset ℕ × Finset ℕ} (hi : i ∈ twoSixAssignments) :
    10 ≤ twoSixPower i ∧ (twoSixPower i = 10 ↔ twoSixBalanced i) := by
  obtain ⟨h1,h2⟩ := mem_product.mp hi
  have hk1 : i.1.card ≤ 2 * 1 := by simpa using card_le_card (mem_powerset.mp h1)
  have hk2 : i.2.card ≤ 2 * 3 := by simpa using card_le_card (mem_powerset.mp h2)
  have ha := saddle_power_min hk1
  have hb := saddle_power_min hk2
  have hc := saddle_power_min_iff hk1
  have hd := saddle_power_min_iff hk2
  unfold twoSixPower twoSixBalanced
  omega

theorem two_six_count :
    (twoSixAssignments.filter (fun i => twoSixPower i = 10)).card = 40 := by
  have he : twoSixAssignments.filter (fun i => twoSixPower i = 10) =
      twoSixAssignments.filter (fun i => i.1.card = 1 ∧ i.2.card = 3) :=
    filter_congr (fun _ hi => (two_six_power hi).2)
  rw [he, twoSixAssignments, filter_product (fun i : Finset ℕ => i.card = 1)
      (fun i : Finset ℕ => i.card = 3),
    ← powersetCard_eq_filter, ← powersetCard_eq_filter, card_product,
    card_powersetCard, card_powersetCard, card_range, card_range]
  decide

/-- Of the 256 labelled assignments, 40 survive at the tenth power. -/
theorem two_six_sum_tendsto (T : Finset ℕ × Finset ℕ → ℕ → ℝ)
    (scale r : ℕ → ℝ) (c : ℝ) (hr : Tendsto r atTop atTop)
    (hmain : ∀ i ∈ twoSixAssignments, twoSixBalanced i →
      Tendsto (fun n => T i n * scale n * r n ^ 10) atTop (𝓝 c))
    (hrest : ∀ i ∈ twoSixAssignments, ¬ twoSixBalanced i →
      ∃ C : ℝ, ∀ᶠ n in atTop, |T i n * scale n * r n ^ twoSixPower i| ≤ C) :
    Tendsto (fun n => (∑ i ∈ twoSixAssignments, T i n) * scale n * r n ^ 10)
      atTop (𝓝 (40 * c)) := by
  have h := leading_power_sum twoSixAssignments twoSixPower 10 T (fun _ => c) scale r hr
    (fun _ hi => (two_six_power hi).1)
    (fun i hi he => hmain i hi ((two_six_power hi).2.mp he))
    (fun i hi hlt => hrest i hi (fun hb => hlt.ne' ((two_six_power hi).2.mpr hb)))
  rw [sum_const, two_six_count, nsmul_eq_mul, Nat.cast_ofNat] at h
  exact h

/-- The sign conclusion in the two-ratio construction. -/
theorem two_six_sum_sign (T : Finset ℕ × Finset ℕ → ℕ → ℝ)
    (R scale r : ℕ → ℝ) (c : ℝ) (hc : c ≠ 0)
    (hr : Tendsto r atTop atTop) (hs : ∀ᶠ n in atTop, 0 < scale n)
    (hmain : ∀ i ∈ twoSixAssignments, twoSixBalanced i →
      Tendsto (fun n => T i n * scale n * r n ^ 10) atTop (𝓝 c))
    (hrest : ∀ i ∈ twoSixAssignments, ¬ twoSixBalanced i →
      ∃ C : ℝ, ∀ᶠ n in atTop, |T i n * scale n * r n ^ twoSixPower i| ≤ C)
    (hR : Tendsto (fun n => R n * scale n * r n ^ 10) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, 0 < ((∑ i ∈ twoSixAssignments, T i n) + R n) * c := by
  refine eventual_leading_sign (F := fun n => ∑ i ∈ twoSixAssignments, T i n)
    hr hs (two_six_sum_tendsto T scale r c hr hmain hrest) hR ?_
  rw [mul_assoc, ← pow_two]
  exact mul_pos (by positivity) (sq_pos_of_ne_zero hc)

end Hopkins
