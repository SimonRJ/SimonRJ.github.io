import Hopkins.NoEscape
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! Disk branches and the inverse map used for saddle selection. -/
namespace Hopkins
open Filter Topology Set Metric

noncomputable def inverseMap (g : ℂ → ℂ) (q : ℕ) (z : ℂ) : ℂ :=
  z * Complex.exp (-(g z/(q:ℂ)))

def DiskBranch (F ψ : ℂ → ℂ) (R : ℝ) : Prop :=
  0 < R ∧ DifferentiableOn ℂ ψ (ball 0 R) ∧ MapsTo ψ (ball 0 R) (ball 0 1) ∧
  ∀ w ∈ ball (0:ℂ) R, F (ψ w) = w


theorem inverseMap_analytic {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (q : ℕ) : AnalyticOnNhd ℂ (inverseMap g q) (ball 0 1) := by
  intro z hz
  unfold inverseMap
  simp only [div_eq_mul_inv]
  exact analyticAt_id.mul (((hg z hz).mul analyticAt_const).neg.cexp)

theorem inverseMap_deriv {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (q : ℕ) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    deriv (inverseMap g q) z =
      Complex.exp (-(g z/(q:ℂ))) * (1 - z * deriv g z / q) := by
  have h := (hasDerivAt_id' z).mul
    (((hg z hz).differentiableAt.hasDerivAt.div_const (q:ℂ)).neg.cexp)
  unfold inverseMap
  rw [h.deriv]
  ring

end Hopkins
