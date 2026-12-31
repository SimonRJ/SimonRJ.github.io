import Hopkins.Opposite

namespace Hopkins
open Complex
open scoped ComplexConjugate

/-- Algebraic two- and six-variable coefficients at the same conjugate pair. -/
theorem phase_values (z : ℂ) (hz : normSq z = 1) (L : ℕ) :
    twoCoeff z (conj z) (L-1) = (↑(chebU z.re (L-1)) : ℂ) ∧
    sixCoeff z (conj z) (L-3) = (↑(chebCube z.re (L-3)) : ℂ) := by
  have hs : z + conj z = 2 * (↑z.re : ℂ) := by rw [add_conj]; simp
  have hp : z * conj z = 1 := by rw [mul_conj,hz,ofReal_one]
  constructor
  · rw [twoCoeff_eq_chebU hs hp]
    exact (map_chebU ofRealHom z.re _).symm
  · rw [sixCoeff_eq_chebCube hs hp]
    exact (map_chebCube ofRealHom z.re _).symm

/-- The product is strictly negative real. The witnesses have the same base point here. -/
theorem phase_product (z : ℂ) (hz : Nonresonant z) (L : ℕ) (hg : Good z L) :
    ∃ u v : ℝ, twoCoeff z (conj z) (L-1) = (u : ℂ) ∧
      sixCoeff z (conj z) (L-3) = (v : ℂ) ∧ u*v < 0 :=
  ⟨_, _, (phase_values z hz.1 L).1, (phase_values z hz.1 L).2, hg.2⟩

open Finset
open scoped Classical
theorem offset_density (z : ℂ) (hz : Nonresonant z) (D : ℕ) :
    ∃ N : ℕ, ∀ B : ℕ, N ≤ B →
        D * ((range B).filter (fun L => ¬ Good z L)).card < B := by
  apply density_zero_of_spacing
  intro J hJ
  obtain ⟨N, hN⟩ := offset_spacing z hz J hJ
  refine ⟨N, ?_⟩
  intro a ha
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi, hbi⟩ := mem_filter.mp hi
  obtain ⟨hj, hbj⟩ := mem_filter.mp hj
  exact hN a ha i hi j hj hbi hbj
end Hopkins
