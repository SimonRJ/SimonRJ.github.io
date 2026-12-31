import Hopkins.WindowOrientation
import Hopkins.WindowTurn

noncomputable section
namespace Hopkins
open Filter Set Topology Metric
open scoped ComplexConjugate

def ArcSafe (g : ℂ → ℂ) (q : ℕ) (R : ℝ) (z : ℂ) : Prop :=
  ‖z‖ ∈ Ioo (0:ℝ) 1 ∧ 0 ≤ (inverseMap g q z).im ∧ cost g q z < -(q:ℝ) * Real.log R

def SmoothLink (P : ℂ → Prop) (a b : ℂ) : Prop :=
  ∃ c : ℝ → ℂ, ContDiff ℝ 1 c ∧ (∀ t, t ≤ 0 → c t = a) ∧ (∀ t, 1 ≤ t → c t = b) ∧
    ∀ t, P (c t)

def PeakLink (P : ℂ → Prop) (a b : ℂ) (U : ℂ → ℂ) : Prop :=
  ∃ c : ℝ → ℂ, ContDiff ℝ 1 c ∧ (∀ t, t ≤ 0 → c t = a) ∧ (∀ t, 1 ≤ t → c t = b) ∧
    (∀ t, t ≠ 1/2 → P (c t)) ∧ ∃ k : ℝ, k ≠ 0 ∧
    ∀ᶠ t in 𝓝 (1/2:ℝ), c t = saddleArc U (k*(t-1/2))

def OuterEnds (g : ℂ → ℂ) (q : ℕ) (R : ℝ) (a b : ℂ) : Prop :=
  ∃ x y : ℂ, x.im = 0 ∧ y.im = 0 ∧ 0 < (inverseMap g q x).re ∧ (inverseMap g q y).re < 0 ∧
    SmoothLink (ArcSafe g q R) x a ∧ SmoothLink (ArcSafe g q R) b y

end Hopkins
