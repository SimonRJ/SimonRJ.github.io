import Hopkins.Gegen
import Hopkins.Spacing
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
The phase is a point on the unit circle. Excluding points with a positive
power on the real axis is exactly the nonresonance needed in the argument.
The proof uses complex multiplication directly, avoiding any branch of log.
-/
namespace Hopkins
open Complex Finset
open scoped ComplexConjugate

def Nonresonant (z : ℂ) : Prop :=
  normSq z = 1 ∧ ∀ k : ℕ, 0 < k → (z ^ k).im ≠ 0

theorem unit_parts (z : ℂ) (hz : normSq z = 1) (n : ℕ) :
    (z^n).im ^ 2 + (z^n).re ^ 2 = 1 := by
  have h : normSq (z^n) = 1 := by rw [map_pow, hz, one_pow]
  rw [normSq_apply] at h
  linarith

theorem unit_recurrence (z : ℂ) (hz : normSq z = 1) (n : ℕ) :
    z^(n+2) = (↑(2*z.re) : ℂ) * z^(n+1) - z^n := by
  have he : z * conj z = 1 := by rw [mul_conj, hz, ofReal_one]
  rw [← add_conj, pow_succ, pow_succ]
  linear_combination -(z^n) * he

theorem real_power (z : ℂ) (hz : normSq z = 1) (n : ℕ) :
    (z ^ n).re = chebT z.re n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [chebT]
  | one => simp [chebT]
  | more n ih ih' =>
    rw [unit_recurrence z hz, sub_re, re_ofReal_mul, ih', ih, chebT]

theorem imag_power_succ (z : ℂ) (hz : normSq z = 1) (n : ℕ) :
    (z ^ (n+1)).im = z.im * chebU z.re n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [chebU]
  | one => simp [chebU, pow_two]; ring
  | more n ih ih' =>
    rw [unit_recurrence z hz (n+1), sub_im, im_ofReal_mul, ih', ih, chebU]
    ring

private theorem unit_abs {a b : ℝ} (h : a^2 + b^2 = 1) : |a| ≤ 1 := by
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg b]

private theorem sign_of_forcing (A u v w : ℝ) (hw : 0 < w)
    (h : |v| < A * |u|) (p : ℝ) (hp : w * p = -A * u - v) : u * p < 0 := by
  rcases lt_trichotomy u 0 with hu | hu | hu
  · rw [abs_of_neg hu] at h
    have hwp : 0 < w*p := by linarith only [hp,h,le_abs_self v]
    exact mul_neg_of_neg_of_pos hu (pos_of_mul_pos_right hwp hw.le)
  · rw [hu, abs_zero, mul_zero] at h
    exact False.elim (not_lt_of_ge (abs_nonneg v) h)
  · rw [abs_of_pos hu] at h
    have hwp : w*p < 0 := by linarith only [hp,h,neg_le_abs v]
    exact mul_neg_of_pos_of_neg hu (neg_of_mul_neg_right hwp hw.le)

/-- A pointwise sufficient condition for the signs to disagree. -/
theorem offset_negative (z : ℂ) (hz : Nonresonant z) (L : ℕ) (hL : 3 ≤ L)
    (h : 6 < (L : ℝ) * z.im ^ 2 * |(z^L).im|) :
    chebU z.re (L-1) * chebCube z.re (L-3) < 0 := by
  have hu := unit_parts z hz.1 L
  have h1 := unit_parts z hz.1 1
  rw [pow_one] at h1
  have hx : |z.re| ≤ 1 := unit_abs (by linarith only [h1] : z.re^2 + z.im^2 = 1)
  have hy := unit_abs h1
  have hs := unit_abs hu
  have ht : |chebT z.re L| ≤ 1 := by
    rw [← real_power z hz.1]
    exact unit_abs (by linarith only [hu] : (z^L).re^2 + (z^L).im^2 = 1)
  have hpos : 0 < 1 - z.re^2 := by
    have hi := hz.2 1 (by decide)
    rw [pow_one] at hi
    linarith only [h1, sq_pos_of_ne_zero hi]
  have hL' : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hl : (0 : ℝ) < L := by linarith
  have se : (z^L).im = z.im * chebU z.re (L-1) := by
    have he := imag_power_succ z hz.1 (L-1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ L)] at he
  have su : |(z^L).im| ≤ |chebU z.re (L-1)| := by
    rw [se, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hy
  let A := (L : ℝ)^2 * (1 - z.re^2) - 1 - 2*z.re^2
  have haux : 3 * (L : ℝ) < A * |(z^L).im| := by
    have hsmall : (1+2*z.re^2) * |(z^L).im| ≤ 3 :=
      calc
        _ ≤ (1+2*z.re^2) := mul_le_of_le_one_right (by positivity) hs
        _ ≤ 3 := by nlinarith [sq_nonneg z.im]
    rw [show z.im ^ 2 = 1 - z.re^2 by linarith only [h1]] at h
    dsimp [A]
    linarith only [mul_lt_mul_of_pos_left h hl, hL', hsmall]
  have ha : 0 < A := pos_of_mul_pos_left (lt_trans (by positivity) haux) (abs_nonneg _)
  have hv : |3 * (L : ℝ) * z.re * chebT z.re L| ≤ 3 * (L : ℝ) := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 3 * (L : ℝ))]
    exact (mul_le_of_le_one_right (by positivity) ht).trans
      (mul_le_of_le_one_right (by positivity) hx)
  refine sign_of_forcing A _ _ ((1-z.re^2)^2 * 8) (by positivity)
    (lt_of_le_of_lt hv (lt_of_lt_of_le haux (mul_le_mul_of_nonneg_left su ha.le))) _ ?_
  rw [mul_assoc, chebCube_closed z.re L hL]

/-- A certificate used at a single phase point before the ratios separate. -/
def Good (z : ℂ) (L : ℕ) : Prop :=
  3 ≤ L ∧ chebU z.re (L-1) * chebCube z.re (L-3) < 0

theorem offset_spacing (z : ℂ) (hz : Nonresonant z) (J : ℕ) (hJ : 0 < J) :
    ∃ N : ℕ, ∀ a : ℕ, N ≤ a → ∀ i ∈ Ico a (a+J), ∀ j ∈ Ico a (a+J),
        ¬Good z i → ¬Good z j → i = j := by
  have hi := hz.2 1 (by decide)
  rw [pow_one] at hi
  obtain ⟨N,hN⟩ := angle_spacing (fun k => (z^k).im) (fun k => (z^k).re)
    (z.im ^ 2) (sq_pos_of_ne_zero hi) (fun a => exists_nat_gt a) (unit_parts z hz.1)
    (by intro n k; dsimp only; rw [pow_add, mul_im, add_comm]) hz.2 J hJ
  refine ⟨max N 3, ?_⟩
  intro a ha i hi' j hj' hbad hbad'
  have small (k : ℕ) (hk : k ∈ Ico a (a+J)) (hn : ¬Good z k) :
      (k : ℝ) * z.im^2 * |(z^k).im| ≤ 6 := by
    have h3 := (mem_Ico.mp hk).1
    have hk3 : 3 ≤ k := by omega
    exact le_of_not_gt (fun h => hn ⟨hk3, offset_negative z hz k hk3 h⟩)
  exact card_le_one.mp (hN a (by omega))
    i (mem_filter.mpr ⟨hi',small i hi' hbad⟩) j (mem_filter.mpr ⟨hj',small j hj' hbad'⟩)

end Hopkins
