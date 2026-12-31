import Hopkins.GaussianContinuation
import Hopkins.MovingData

/-! The strictly positive scale multiplying the signed saddle multiplier. -/
noncomputable section
namespace Hopkins
open Filter Topology Real

def leadingCost [Palette] (q L j n : ℕ) (f : ℕ → ℕ) (z w : ℂ) : ℝ :=
  let r := (paperRank q L j n : ℝ)
  let C := ratioLayout paperScale paperCore q L j n
  let g := columnPhase f r
  2 * cost g ((C.first:ℝ)/r) z + 6 * cost g ((C.second:ℝ)/r) w

def leadingScale [Palette] (q L j n : ℕ) (f : ℕ → ℕ) (z w : ℂ) : ℝ :=
  let r := (paperRank q L j n : ℝ)
  twoSixGaussian * r ^ (paperTailDegree q L j n) / r ^ 10 *
    Real.exp (r * leadingCost q L j n f z w)

theorem leadingScale_pos [Palette] {q L j n : ℕ} (hr : 0 < paperRank q L j n)
    (f : ℕ → ℕ) (z w : ℂ) : 0 < leadingScale q L j n f z w :=
  mul_pos (div_pos (mul_pos twoSixGaussian_pos (pow_pos (Nat.cast_pos.mpr hr) _))
    (pow_pos (Nat.cast_pos.mpr hr) _)) (Real.exp_pos _)

end Hopkins
