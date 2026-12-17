import Obstructions

namespace EffectiveCut
open AllBands Through32 Uniform

/-- The large numbers here occur only as symbolic bounds. -/
def exponent (r : ℕ) : ℕ := 2000*r^2*4^r
def fixedLimit (r : ℕ) : ℕ := 2^(exponent r)
def limit (L : ℕ) := max L (fixedLimit L)
def Edge16Input (m : Rows) (s : ℕ) := Length16.Checks s (fun i => m 16 s (2*s-1+i))

theorem fixed_mono {r t : ℕ} (h : r ≤ t) : fixedLimit r ≤ fixedLimit t := by
  unfold fixedLimit exponent
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))
    (Nat.pow_le_pow_right (by decide) h)

/-- Given the joint estimates beyond L and the explicit fixed-length estimates,
    a single cutoff works at all lengths. -/
theorem uniform (m : Rows) (center : Inputs m)
    (L : ℕ) (hl : 100 ≤ L) (outer : ExteriorInputs m L (limit L))
    (shorter : ∀ r s, 13 ≤ r → r ≤ 15 → 2 ≤ s → Required m r s)
    (sixteen : ∀ s, 2 ≤ s → Edge16Input m s)
    (fixed : ∀ r s, 17 ≤ r → fixedLimit r ≤ s → Required m r s)
    (r s : ℕ) (hr : 13 ≤ r) (hs : limit L ≤ s) :
    Required m r s := by
  unfold limit at hs
  by_cases h : L ≤ r
  · exact joint center outer hl (le_max_left _ _) r s h hs
  by_cases low : r ≤ 15
  · exact shorter r s hr low (by omega)
  by_cases e : r = 16
  · subst r
    exact Length16.original m s (by omega) (sixteen s (by omega))
  exact fixed r s (by omega) (le_trans (fixed_mono (by omega : r ≤ L)) (by omega))

#print axioms fixed_mono
#print axioms uniform
end EffectiveCut
