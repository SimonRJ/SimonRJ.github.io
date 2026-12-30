import Hopkins.ReductionEnd

namespace Hopkins

/-- A coordinate (numbered from one) and a rational lower threshold. -/
abbrev Test := ℕ × ℚ

def Pass (x : ℕ → ℝ) (t : Test) : Prop := (t.2 : ℝ) ≤ x (t.1+1)

end Hopkins
