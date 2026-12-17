import Allocation

/-!
Sections 7 and 8 of Even.tex. Once the reserve row has been shifted to
start at zero, the desired slope is the jump from -1 to 0 after convolution
with a centered interval. Degrees are integers, interval radii are natural.
-/

namespace EvenReserve
open OddLayers Finset

/-- The full reserve receives w copies. If b > 0, also use one copy from
a separate centered interval with raw radius b. -/
theorem alignment (n h : ℕ) (hn : 9 ≤ n) (hn' : n ≤ 127) (hh : 128 ≤ h) :
    ∃ w b : ℕ, 1 ≤ w ∧ b < n-2 ∧ h = (n-2)*w+1+b ∧ 6*(w+1) ≤ h := by
  let w := (h-1)/(n-2)
  let b := (h-1)%(n-2)
  have hb : b < n-2 := Nat.mod_lt (h-1) (by omega)
  have eq : b+(n-2)*w = h-1 := Nat.mod_add_div _ _
  have wpos : 1 ≤ w := by
    by_contra! neg
    have : w = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ neg)
    rw [this,mul_zero] at eq
    omega
  have lo : 7*w ≤ (n-2)*w := Nat.mul_le_mul_right w (by omega)
  exact ⟨w,b,wpos,hb,by omega,by omega⟩

/-- Raw bulk level interval with radius c, centered at zero. -/
def level (v : ZRow) (c : ℕ) : ZRow := block (-(c:ℤ)) (2*c) v

/-- At the aligned position, the slope is exactly the reserve coefficient at c. -/
theorem jump (v : ZRow) (zero : ∀ j : ℤ, j < 0 → v j = 0) (c : ℕ) :
    level v c 0 - level v c (-1) = v c := by
  unfold level
  have d := blockDiff (-(c:ℤ)) (2*c) v (-1)
  rw [show (-1:ℤ)+1=0 by omega, show (0:ℤ) - -(c:ℤ) = c by omega,
    zero (-1 - -(c:ℤ) - ↑(2*c)) (by omega), sub_zero] at d
  exact d

/-- Symmetry and unimodality propagate positivity at the first point
to every retained interval, without a separate support assumption. -/
theorem jumpStrong (v : ZRow) (h c : ℕ) (center : Centered (2*(h:ℤ)-1) v)
    (zero : ∀ j : ℤ, j < 0 → v j = 0) (pos : 1 ≤ v 0) (hc : c < 2*h) :
    1 ≤ level v c 0 - level v c (-1) := by
  rw [jump v zero]
  exact pos.trans (center.inward 0 c (by omega) (by omega))

def bulk (v : ZRow) (N : ℕ) (c : ℕ → ℕ) (w : ℕ → ℤ) : ZRow :=
  fun j => ∑ i ∈ range N, w i * level v (c i) j

/-- Weight the retained intervals by their lengths. Each contributes at
least its mass divided by 4h. Discarded intervals contribute at least zero. -/
theorem massGain (v : ZRow) (h N : ℕ) (c : ℕ → ℕ) (w : ℕ → ℤ)
    (hw : ∀ i < N, 0 ≤ w i) (center : Centered (2*(h:ℤ)-1) v)
    (zero : ∀ j : ℤ, j < 0 → v j = 0) (pos : 1 ≤ v 0) :
    (∑ i ∈ range N, if c i < 2*h then w i * (2*(c i:ℤ)+1) else 0) ≤
      (4*(h:ℤ))*(bulk v N c w 0 - bulk v N c w (-1)) := by
  unfold bulk
  rw [← sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [← mul_sub, mul_left_comm]
  have hwi := hw i (mem_range.mp hi)
  split
  · rename_i hc
    apply mul_le_mul_of_nonneg_left _ hwi
    have hs := jumpStrong v h (c i) center zero pos hc
    have hmul := mul_le_mul_of_nonneg_left hs (show (0:ℤ) ≤ 4*h by omega)
    rw [mul_one] at hmul
    exact le_trans (by omega) hmul
  · rw [jump v zero]
    exact mul_nonneg hwi (mul_nonneg (by omega) (center.nonneg _))

#print axioms alignment
#print axioms jump
#print axioms jumpStrong
#print axioms massGain
end EvenReserve
