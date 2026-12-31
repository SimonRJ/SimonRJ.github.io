import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spacing of exceptional angles

For the intended application, `s n` and `c n` are the sine and cosine of `n * θ`.
The irrationality hypothesis is used only to exclude zeros of `s` at positive
indices. The counting argument gives natural density zero using integer bounds.
-/

namespace Hopkins

open Finset

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Two small sine values force a small sine at their index gap. -/
theorem sine_gap_bound (s c : ℕ → R)
    (hunit : ∀ n, s n ^ 2 + c n ^ 2 = 1)
    (hadd : ∀ n k, s (n + k) = s n * c k + c n * s k) (n k : ℕ) :
    s k ^ 2 ≤ 2 * (s n ^ 2 + s (n + k) ^ 2) := by
  have h₁ : (s (n + k) - s n * c k) ^ 2 = (c n * s k) ^ 2 := by
    rw [hadd, add_sub_cancel_left]
  have h₂ : (s n * s k) ^ 2 + (s n * c k) ^ 2 = s n ^ 2 := by
    rw [mul_pow, mul_pow, ← mul_add, hunit, mul_one]
  have h₃ : (s n * s k) ^ 2 + (c n * s k) ^ 2 = s k ^ 2 := by
    rw [mul_pow, mul_pow, ← add_mul, hunit, one_mul]
  linarith only [h₁, h₂, h₃, sq_nonneg (s n * s k), sq_nonneg (s (n + k) + s n * c k)]

private theorem abs_sq_eq (x : R) : |x| ^ 2 = x ^ 2 := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, neg_sq]

/-- At most one index per sufficiently late block meets the exceptional inequality. -/
theorem angle_spacing (s c : ℕ → R) (h : R) (hh : 0 < h)
    (harch : ∀ a : R, ∃ n : ℕ, a < (n : R))
    (hunit : ∀ n, s n ^ 2 + c n ^ 2 = 1)
    (hadd : ∀ n k, s (n + k) = s n * c k + c n * s k)
    (hirr : ∀ k, 0 < k → s k ≠ 0) (J : ℕ) (hJ : 0 < J) :
    ∃ N : ℕ, ∀ a : ℕ, N ≤ a →
      ((Ico a (a + J)).filter (fun L : ℕ => (L : R) * h * |s L| ≤ 6)).card ≤ 1 := by
  let cutoff := fun k : ℕ => 12 / (h * |s k|)
  obtain ⟨j, _, hj⟩ := exists_max_image (Icc 1 J) cutoff ⟨1, mem_Icc.mpr ⟨le_rfl, hJ⟩⟩
  obtain ⟨N, hN⟩ := harch (cutoff j)
  have small (k L : ℕ) (hk : 0 < k) (hkJ : k ≤ J) (hL : N ≤ L)
      (he : (L : R) * h * |s L| ≤ 6) : 4 * s L ^ 2 < s k ^ 2 := by
    have hc : 12 / (h * |s k|) < (L : R) :=
      lt_of_le_of_lt (hj k (mem_Icc.mpr ⟨hk, hkJ⟩)) (hN.trans_le (Nat.cast_le.mpr hL))
    have hpos := mul_pos hh (abs_pos.mpr (hirr k hk))
    have hb := (div_lt_iff₀ hpos).mp hc
    have ht : 2 * |s L| < |s k| := by
      apply lt_of_not_ge
      intro hn
      have hm := mul_le_mul_of_nonneg_left hn (show 0 ≤ (L : R) * h by positivity)
      linarith only [hb, hm, he]
    have hs := pow_lt_pow_left₀ ht (by positivity) (show 2 ≠ (0 : ℕ) by decide)
    rw [mul_pow, abs_sq_eq, abs_sq_eq] at hs
    linarith only [hs]
  refine ⟨N, ?_⟩
  intro a ha
  let S := (Ico a (a + J)).filter (fun L : ℕ => (L : R) * h * |s L| ≤ 6)
  have sep (x y : ℕ) (hx : x ∈ S) (hy : y ∈ S) (hxy : x < y) : False := by
    obtain ⟨hx', ex⟩ := mem_filter.mp hx
    obtain ⟨hy', ey⟩ := mem_filter.mp hy
    obtain ⟨hax, _⟩ := mem_Ico.mp hx'
    obtain ⟨hay, hya⟩ := mem_Ico.mp hy'
    have hk : 0 < y - x := by omega
    have hkJ : y - x ≤ J := by omega
    have sx := small (y - x) x hk hkJ (ha.trans hax) ex
    have sy := small (y - x) y hk hkJ (ha.trans hay) ey
    have hgap := sine_gap_bound s c hunit hadd x (y - x)
    rw [Nat.add_sub_of_le hxy.le] at hgap
    linarith only [sx, sy, hgap]
  apply card_le_one.mpr
  intro x hx y hy
  exact le_antisymm (le_of_not_gt (sep y x hy hx)) (le_of_not_gt (sep x y hx hy))

/-- A prefix of length `N`, followed by blocks of length `J` containing at most
one exception each. Rounding the final block up costs at most one extra exception. -/
theorem count_of_spacing (p : ℕ → Prop) [DecidablePred p] (N J : ℕ) (hJ : 0 < J)
    (hp : ∀ a : ℕ, N ≤ a → ((Ico a (a + J)).filter p).card ≤ 1) (B : ℕ) :
    ((range B).filter p).card ≤ N + (B / J + 1) := by
  have blocks (b : ℕ) : ((range (N + J * b)).filter p).card ≤ N + b := by
    induction b with
    | zero => simpa using card_filter_le (range N) p
    | succ b ih =>
      have split : range (N + J * (b + 1)) =
          range (N + J * b) ∪ Ico (N + J * b) (N + J * b + J) := by
        rw [Nat.mul_succ, ← Nat.add_assoc, range_eq_Ico,
          Ico_union_Ico_eq_Ico (Nat.zero_le _) (Nat.le_add_right _ _)]
      rw [split, filter_union, ← Nat.add_assoc N b 1]
      exact (card_union_le _ _).trans (add_le_add ih (hp _ (Nat.le_add_right _ _)))
  have cover : B ≤ N + J * (B / J + 1) :=
    (Nat.lt_mul_div_succ B hJ).le.trans (Nat.le_add_left _ _)
  exact (card_le_card (filter_subset_filter p (range_mono cover))).trans (blocks _)

/-- Arbitrarily large eventual gaps imply density zero. For each multiplier
`D`, use blocks longer than `2 * D` and absorb the fixed prefix into the remaining half. -/
theorem density_zero_of_spacing (p : ℕ → Prop) [DecidablePred p]
    (hp : ∀ J : ℕ, 0 < J → ∃ N : ℕ, ∀ a : ℕ, N ≤ a →
      ((Ico a (a + J)).filter p).card ≤ 1) (D : ℕ) :
    ∃ N : ℕ, ∀ B : ℕ, N ≤ B → D * ((range B).filter p).card < B := by
  obtain ⟨N, hN⟩ := hp (2 * D + 1) (Nat.succ_pos _)
  refine ⟨2 * D * (N + 1) + 1, ?_⟩
  intro B hB
  have hc := count_of_spacing p N (2 * D + 1) (Nat.succ_pos _) hN B
  have hb := Nat.mul_div_le B (2 * D + 1)
  linarith only [Nat.mul_le_mul_left D hc, hB, hb, Nat.zero_le (B / (2 * D + 1))]

/-- The exceptional angles have natural density zero. -/
theorem angle_density_zero (s c : ℕ → R) (h : R) (hh : 0 < h)
    (harch : ∀ a : R, ∃ n : ℕ, a < (n : R))
    (hunit : ∀ n, s n ^ 2 + c n ^ 2 = 1)
    (hadd : ∀ n k, s (n + k) = s n * c k + c n * s k)
    (hirr : ∀ k, 0 < k → s k ≠ 0) (D : ℕ) :
    ∃ N : ℕ, ∀ B : ℕ, N ≤ B →
      D * ((range B).filter (fun L : ℕ => (L : R) * h * |s L| ≤ 6)).card < B :=
  density_zero_of_spacing _ (angle_spacing s c h hh harch hunit hadd hirr) D

end Hopkins
