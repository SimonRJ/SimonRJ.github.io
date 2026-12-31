import Hopkins.BlockLimit

noncomputable section
namespace Hopkins
open Filter

def edgeWeight (η : ℝ) (m k : ℕ) : ℝ :=
  η^k * ((1 - 1/(m:ℝ)^2)^k - 1) * m / k

def edgeSum [Palette] (η : ℝ) (t N : ℕ) (ω : ℕ → ℝ) :=
  ∑ k ∈ Finset.Ico t ((2^N)^4), edgeWeight η (t^4) k * (exponentialX ω k - 1)

def edgeEvent [Palette] (η : ℝ) : Set (ℕ → ℝ) :=
  {ω | ∃ᶠ t in atTop, ∃ᶠ N in atTop, edgeStep < edgeSum η t N ω}

end Hopkins
