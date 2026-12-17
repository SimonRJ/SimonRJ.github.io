import TailDrop
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum

/-! Part XVI, moment appendix. Binomial sums on a finite product and
the intervals used for standardised raw rows and smoothed rows. -/
namespace RawMoments
open Finset

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

def box (z l u : F) : Prop := l ≤ z ∧ z ≤ u

section Intervals
variable {x y l u v w : F}

theorem box.add (h : box x l u) (k : box y v w) : box (x+y) (l+v) (u+w) :=
  ⟨add_le_add h.1 k.1, add_le_add h.2 k.2⟩

theorem box.scale (h : box x l u) (t : F) (ht : 0 ≤ t) :
    box (t*x) (t*l) (t*u) :=
  ⟨mul_le_mul_of_nonneg_left h.1 ht, mul_le_mul_of_nonneg_left h.2 ht⟩

theorem box.positiveMul (h : box x l u) (k : box y v w)
    (hl : 0 ≤ l) (hv : 0 ≤ v) : box (x*y) (l*v) (u*w) :=
  ⟨mul_le_mul h.1 k.1 hv (hl.trans h.1),
    mul_le_mul h.2 k.2 (hv.trans k.1) ((hl.trans h.1).trans h.2)⟩

theorem box.symmetric (h : box x l u) (hl : 0 ≤ l) : box x (-u) u :=
  ⟨(neg_nonpos.mpr ((hl.trans h.1).trans h.2)).trans (hl.trans h.1),h.2⟩

theorem box.symMul (h : box x (-u) u) (k : box y (-w) w) :
    box (x*y) (-(u*w)) (u*w) := by
  have hw : 0 ≤ w := by linarith only [k.1,k.2]
  rcases le_total 0 x with hx|hx
  · constructor
    · linarith only [mul_le_mul_of_nonneg_left k.1 hx, mul_le_mul_of_nonneg_right h.2 hw]
    · linarith only [mul_le_mul_of_nonneg_left k.2 hx, mul_le_mul_of_nonneg_right h.2 hw]
  constructor
  · linarith only [mul_le_mul_of_nonpos_left k.2 hx, mul_le_mul_of_nonneg_right h.1 hw]
  · linarith only [mul_le_mul_of_nonpos_left k.1 hx, mul_le_mul_of_nonneg_right h.1 hw]

omit [Field F] [IsStrictOrderedRing F] in
theorem box.enlarge (h : box x l u) (lower : v ≤ l) (upper : u ≤ w) : box x v w :=
  ⟨lower.trans h.1,h.2.trans upper⟩

omit [Field F] [IsStrictOrderedRing F] in
theorem box.congr (h : box x l u) (he : x = y) : box y l u := he ▸ h

omit [Field F] [IsStrictOrderedRing F] in
theorem exactBox (x : F) : box x x x := ⟨le_rfl,le_rfl⟩

end Intervals

/-- Bounds for a single centred variable on its own standard deviation scale. -/
structure Standard (M : ℕ → F) : Prop where
  zero : M 0 = 1
  one : M 1 = 0
  two : M 2 = 1
  three : box (M 3) (-(1/1000)) (1/1000)
  four : box (M 4) (2999/1000) (3003/1000)
  five : box (M 5) (-(15/1000)) (15/1000)
  six : box (M 6) (1498/100) (1505/100)
  seven : box (M 7) (-(15/100)) (15/100)
  eight : box (M 8) 104 106

/-- Bounds after adding a centred uniform variable on the original scale. -/
structure Jittered (M : ℕ → F) : Prop where
  zero : M 0 = 1
  one : M 1 = 0
  two : box (M 2) 1 (1000058/1000000)
  three : box (M 3) (-(1/1000)) (1/1000)
  four : box (M 4) (2999/1000) (30034/10000)
  five : box (M 5) (-(1501/100000)) (1501/100000)
  six : box (M 6) (1498/100) (15053/1000)
  seven : box (M 7) (-(1501/10000)) (1501/10000)
  eight : box (M 8) 104 (106025/1000)

/-- Binomial formula for the moments of aX + bY, with independent X,Y. -/
def combine (a b : F) (M N : ℕ → F) (n : ℕ) : F :=
  ∑ i ∈ range (n+1), (n.choose i : F) * a^i * b^(n-i) * (M i * N (n-i))

variable {ι κ : Type*}

def moment (S : Finset ι) (p X : ι → F) (n : ℕ) : F :=
  ∑ i ∈ S, p i * X i ^ n

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem product_moment (S : Finset ι) (T : Finset κ)
    (p X : ι → F) (q Y : κ → F) (a b : F) :
    moment (S ×ˢ T) (fun z => p z.1 * q z.2) (fun z => a*X z.1 + b*Y z.2) =
      combine a b (moment S p X) (moment T q Y) := by
  funext n
  simp only [moment, combine, sum_product, add_pow, mul_sum]
  rw [sum_comm]
  simp_rw [sum_comm (s := S) (t := range (n+1))]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [sum_mul, mul_sum]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  ring

#print axioms product_moment
end RawMoments
