import Hopkins.Update

noncomputable section
namespace Hopkins

/-- Block with indices m⁴ through (2m)⁴−1 for use at m = 2^j. -/
def randomBlock [Palette] (ω : ℕ → ℝ) (m : ℕ) (z : ℂ) :=
   ∑ k ∈ Finset.Ico (m^4) ((2*m)^4), (limitCoeff (exponentialX ω) 1 k : ℂ) * z^k

end Hopkins
