import Edge16
import Fourier
import Through32

namespace Length16
open Edge16

-- Explicit assumptions corresponding to the different parts of the paper.
structure Checks (s : ℕ) (m : ℕ → ℤ) : Prop where
  sym : ∀ i ≤ 12*s+1, m (12*s+1-i) = m i
  direct : s ≤ 2048 → ∀ i, 1 ≤ i → i ≤ 12*s → Minor m i
  first : 2049 ≤ s → ∀ i, 1 ≤ i → i+23 ≤ 2*s → Minor m i
  second : 2049 ≤ s → ∀ i, 2*s ≤ i+22 → i ≤ 3*s → Minor m i
  integral : 2049 ≤ s → ∀ i, 3*s ≤ i → 2*i ≤ 11*s → Minor m i
  central : ∀ i, 16*s ≤ 2*(2*s-1+i)+s → 2*(2*s-1+i) ≤ 16*s+s → Minor m i

theorem strict {s : ℕ} (hs : 1 ≤ s) (m : ℕ → ℤ) (h : Checks s m)
    (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 12*s) : Minor m i := by
  by_contra bad
  obtain ⟨big,a,b⟩ := residual m hs lo hi h.sym h.direct h.first h.second h.central bad
  by_cases c : i ≤ 6*s
  · exact bad (h.integral big i (by omega) (by omega))
  exact bad (reflect _ _ lo (by omega) h.sym
    (h.integral big (12*s+1-i) (by omega) (by omega)))

theorem original (m : AllBands.Rows) (s : ℕ) (hs : 2 ≤ s)
    (checks : Checks s (fun i => m 16 s (2*s-1+i))) :
    Through32.Required m 16 s := by
  intro i lo hi
  simp [Through32.rightStart] at hi
  have q := strict (by omega : 1 ≤ s) _ checks (i-(2*s-1)) (by omega) (by omega)
  simp only [Minor] at q
  unfold Through32.minor
  rw [show 2*s-1+(i-(2*s-1)-1)=i-1 by omega,
      show 2*s-1+(i-(2*s-1)+1)=i+1 by omega,
      show 2*s-1+(i-(2*s-1))=i by omega] at q
  exact le_of_lt q

variable {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]

theorem integralBudget (J H disk ann secondary far : α)
    (hj : 300 ≤ J) (hh : 196 ≤ H)
    (near : 4*J*H ≤ 1000*disk) (tail : -(J*H) ≤ 1000*ann)
    (other : -J ≤ 1000*secondary) (remote : -1 ≤ far) :
    0 < disk+ann+secondary+far := by
  have key := mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ J)
  linarith

theorem orientation (I₁ I₂ a b : α) (p : 1 ≤ 1000*I₂)
    (q : 1 ≤ 910*I₁ + 90*I₂) (angle : 9*(a^2+b^2) ≤ 100*b^2) :
    a^2+b^2 ≤ 1000*(a^2*I₁+b^2*I₂) := by
  have u := mul_le_mul_of_nonneg_left p (show 0 ≤ 91*b^2-9*a^2 by linarith)
  have v := mul_le_mul_of_nonneg_left q (sq_nonneg a)
  linarith only [u,v]

#print axioms strict
#print axioms original
#print axioms integralBudget
#print axioms orientation
end Length16

namespace LongCycles
variable {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]

/-- Transfer of the two adjacent logarithmic corrections. -/
theorem margin (K r before after previous next : α)
    (hK : 0 < K) (h : 512*K^2 ≤ r)
    (raw : 1 ≤ K*(before-after))
    (a : r*(before-previous) ≤ 54*K)
    (b : r*(next-after) ≤ 54*K) : next < previous := by
  have hr : 0 < r := lt_of_lt_of_le (by positivity) h
  have t := mul_le_mul_of_nonneg_left raw hr.le
  have p := mul_le_mul_of_nonneg_left a hK.le
  have q := mul_le_mul_of_nonneg_left b hK.le
  apply lt_of_mul_lt_mul_left _ (mul_nonneg hr.le hK.le)
  linarith only [h,p,q,t,sq_pos_of_pos hK]

/-- A legal-assignment count gives a stronger minor after factorial scaling. -/
theorem factorialGap (n prev mid next cPrev cMid cNext factor : α)
    (count : prev*next ≤ mid*mid)
    (a : prev = cPrev*factor) (b : mid=cMid*(n*factor))
    (c : next=cNext*((n+1)*n*factor)) (hn : 0<n) (pos : 0 < factor) :
    (n+1)*cPrev*cNext ≤ n*cMid*cMid := by
  apply le_of_mul_le_mul_left _ (show 0 < n*factor^2 from mul_pos hn (sq_pos_of_pos pos))
  rw [a,b,c] at count
  linarith only [count]

#print axioms margin
#print axioms factorialGap
end LongCycles
