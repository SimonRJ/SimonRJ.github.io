import Hopkins.Contour

namespace Hopkins

/-- A simple root of the phase critical point equation. -/
def SimpleAt (G : ℂ → ℂ) (q : ℕ) (z : ℂ) : Prop :=
  z * deriv G z = (q:ℂ) ∧ deriv (fun u => u * deriv G u) z ≠ 0

end Hopkins
