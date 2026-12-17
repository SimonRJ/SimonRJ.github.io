import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Weighted finite prefixes of the slot cutoff. All rows are already tilted,
so multiplication by x becomes the shift times z. The block p is the sum of
G_l for l<s, e is G_s, and d is the sum at larger occupancies. -/
namespace OddSlot
open Finset
variable {α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]

def divide (z : α) (f : ℕ → α) : ℕ → α
  | 0 => f 0
  | k+1 => f (k+1)-z*divide z f k

def raw (z : α) (p e : ℕ → α) : ℕ → α
  | 0 => p 0 + e 0
  | k+1 => p (k+1) + e (k+1) + z*p k

omit [LinearOrder α] [IsStrictOrderedRing α] in
theorem cut (z : α) (p e : ℕ → α) (k : ℕ) :
    divide z (raw z p e) k = p k + divide z e k := by
  induction k with
  | zero => simp [raw,divide]
  | succ k ih =>
    rw [divide,divide,raw,ih]
    ring

def missing (z : α) (e : ℕ → α) (k : ℕ) := e k - divide z e k

theorem missingStep (z : α) (hz : 0 ≤ z) (hu : 2*z ≤ 1) (e : ℕ → α)
    (he : ∀ j, 0 ≤ e j) (k : ℕ) :
    2*|missing z e (k+1)| ≤ e k + |missing z e k| := by
  have a := mul_le_mul_of_nonneg_right hu (abs_nonneg (divide z e k))
  have b : |divide z e k| ≤ e k + |missing z e k| := by
    have c := abs_sub (e k) (missing z e k)
    rw [abs_of_nonneg (he k),show e k - missing z e k = divide z e k by
      unfold missing;ring] at c
    exact c
  have c : missing z e (k+1) = z * divide z e k := by
    unfold missing;rw [divide];ring
  have e1 : |z * divide z e k| ≤ z * |divide z e k| := by
    apply abs_le.mpr
    constructor
    · simpa only [mul_neg] using mul_le_mul_of_nonneg_left (neg_abs_le (divide z e k)) hz
    · exact mul_le_mul_of_nonneg_left (le_abs_self _) hz
  rw [c]
  rw [mul_assoc, one_mul] at a
  linarith only [a,b,e1]

theorem missingSum (z : α) (hz : 0 ≤ z) (hu : 2*z ≤ 1) (e : ℕ → α)
    (he : ∀ j, 0 ≤ e j) (n : ℕ) :
    (∑ j ∈ range n, |missing z e j|) + 2*|missing z e n| ≤ ∑ j ∈ range n, e j := by
  induction n with
  | zero => simp [missing,divide]
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ]
    linarith only [ih, missingStep z hz hu e he n]

theorem errorBound (z : α) (hz : 0 ≤ z) (hu : 2*z ≤ 1) (p e d : ℕ → α)
    (he : ∀ j, 0 ≤ e j) (hd : ∀ j, 0 ≤ d j) (n : ℕ) :
    (∑ j ∈ range n, |p j + e j + d j - divide z (raw z p e) j|) ≤
       ∑ j ∈ range n, (e j + d j) := by
  calc
    _ ≤ ∑ j ∈ range n, (|missing z e j| + d j) := by
      apply sum_le_sum
      intro j _
      rw [cut,show p j + e j + d j - (p j + divide z e j) = missing z e j + d j by
        unfold missing; ring]
      simpa only [abs_of_nonneg (hd j)] using abs_add_le (missing z e j) (d j)
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib]
      have a := missingSum z hz hu e he n
      linarith only [a,abs_nonneg (missing z e n)]

theorem gain (z : α) (hz : 0 ≤ z) (hu : 2*z ≤ 1) (p e d : ℕ → α)
    (he : ∀ j, 0 ≤ e j) (hd : ∀ j, 0 ≤ d j) (k : ℕ)
    (M F : ℕ → α) (hm : M = divide z (raw z p e)) (hf : ∀ j, F j = p j + e j + d j)
    (margin : 2 * (∑ j ∈ range (k+3), (e j+d j)) < 2*F (k+1) - F k - F (k+2)) :
    M k + M (k+2) < 2*M (k+1) := by
  have b : (∑ j ∈ range (k+3), |F j-M j|) ≤ ∑ j ∈ range (k+3), (e j + d j) := by
    simp_rw [hm,hf]
    exact errorBound z hz hu p e d he hd _
  have a : 0 ≤ ∑ j ∈ range k, |F j-M j| := sum_nonneg (fun _ _ => abs_nonneg _)
  rw [sum_range_succ, sum_range_succ, sum_range_succ] at b
  linarith only [b,a,margin,le_abs_self (F (k+1)-M (k+1)),
    neg_le_abs (F k - M k),neg_le_abs (F (k+2)-M (k+2)),
    abs_nonneg (F k - M k),abs_nonneg (F (k+2)-M (k+2))]

#print axioms cut
#print axioms missingStep
#print axioms missingSum
#print axioms errorBound
#print axioms gain
end OddSlot
