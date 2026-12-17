import TailDrop
namespace TailDrop

/-- A rational form of the scale comparison in Section 2. -/
theorem farScale (s a b : ℚ) (hs : 0 ≤ s)
    (sum : s^2 = a^2+b^2) : 258*a + 9*b ≤ 260*s := by
  by_contra! bad
  have h := pow_lt_pow_left₀ bad (show 0 ≤ 260*s by positivity) (by decide : 2 ≠ 0)
  linarith only [h,sum,sq_nonneg (9*a-258*b),sq_nonneg a,sq_nonneg b]

theorem farIndex (s a b x q u v mu : ℚ) (hs : 0 ≤ s)
    (sum : s^2 = a^2+b^2) (far : 26*s ≤ 10*(x-1/2-u-v))
    (offset : mu ≤ u+1/2) (peak : 100*(q-v) ≤ 9*b) :
    mu+258/100*a ≤ x-q := by
  linarith only [farScale s a b hs sum,far,offset,peak]

theorem nearIndex (a p c m : ℚ) (ha : 38 ≤ a)
    (near : p+c+1/2-m ≤ 19/10*a) : p+c+1 ≤ m+192/100*a := by
  linarith only [ha,near]

theorem bothOffsets (sigma m p : ℚ) (ha : 38 ≤ sigma)
    (lo : -(6/100)*sigma-1/2 ≤ p-(m-1/2))
    (hi : p-(m-1/2) ≤ (6/100)*sigma+1/2) :
    |p-(m-1/2)| ≤ 9/100*sigma ∧ |p+1/2-m| ≤ 11/100*sigma ∧
    |p-m| ≤ 9/100*sigma ∧ |p+1-m| ≤ 9/100*sigma ∧
    |p+1+1/2-m| ≤ 11/100*sigma := by
  simp only [abs_le]
  repeat' constructor
  all_goals linarith only [ha,lo,hi]

#print axioms farScale
#print axioms farIndex
#print axioms nearIndex
#print axioms bothOffsets
end TailDrop
