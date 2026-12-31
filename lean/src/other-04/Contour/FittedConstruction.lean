import Contour.FittedDomain
import Contour.FittedSolution
import Contour.ReferenceMoments
import Contour.HighAtWidth
import Contour.FittedPairIdentity

/-! The unconditional sample and contour assertions and their exact
interface with the remaining local inequalities. -/
noncomputable section
variable [Contour.Tilt.Setup]
open MeasureTheory Finset UnitAddTorus Real Metric
namespace Contour.Torus.Iterated.Fitted.Outside
open OPAC038 OPAC038.Torus OPAC038.Torus.Iterated OPAC038.Torus.Iterated.Fitted OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled FittedReference

variable {a : Sample} {f : ℕ → ℕ} {R C : ℝ}

/-- All conclusions here use the fitted sample and the actual regular
profile. In particular there is no analytic assumption in the type of
the cofinal construction theorem below. -/
structure PreparedColumn (a : Sample) (f : ℕ → ℕ) (R : ℝ) : Prop where
  safe : Safe a f R
  domain : (fittedSource a f).Domain R
  cost : ∀ k, ∑ j, (fittedSource a f).traceCost R k j ≤ 1/100
  sharp : ∀ k, ∑ j, (fittedSource a f).traceCost R k j ≤ tol
  quiet : ∀ j : Fin a.tail.length,
    (fittedSource a f).width j.succ ≤ tol/2 * laterDepth a j
  energy : Outlier.energy (index a.u) (standard a.M) f (topTurns a f * R) =
    (N a : ℝ)^2 * R^2

theorem prepared_uniform (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → Cap (WindowLaw.rank a.row) a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f → PreparedColumn a f R := by
  obtain ⟨m₀,H₀⟩ := fitted_safe R hR
  obtain ⟨m₁,H₁⟩ := fitted_domain R hR
  obtain ⟨m₂,H₂⟩ := fitted_trace_cost R (by linarith)
  obtain ⟨m₃,H₃⟩ := trace_cost_small (R:=R) (by linarith) tol_pos
  obtain ⟨m₄,H₄⟩ := fitted_quiet (half_pos tol_pos)
  refine ⟨m₀+m₁+m₂+m₃+m₄,?_⟩
  intro b h bd p hp reg
  exact ⟨H₀ b (by omega) bd p hp reg,H₁ b (by omega) bd p hp reg,
    H₂ b (by omega) bd p hp reg,H₃ b (by omega) bd p hp reg,H₄ b (by omega) bd p hp reg,top_high_energy hp reg _⟩

theorem PreparedColumn.trace_bound (p : PreparedColumn a f R)
    (u : Index a → Disk R) (bu : ‖u‖ ≤ 1/8) (k : ↥(powers a f)) :
    ‖(fittedSource a f).P (laws a R) u k - 1‖ ≤ 1/100 ∧
      99/100 ≤ ‖(fittedSource a f).P (laws a R) u k‖ := by
  letI : ∀ i, IsProbabilityMeasure (laws a R i) := prob a p.domain.hr
  have b := ((fittedSource a f).trace_bound (laws a R) (support a p.domain.hr) u bu k).trans (p.cost k)
  refine ⟨b,?_⟩
  have z := norm_sub_norm_le (1:ℂ) ((fittedSource a f).P (laws a R) u k)
  rw [norm_one,norm_sub_rev] at z
  linarith only [z,b]

theorem PreparedColumn.solve (p : PreparedColumn a f R) (n : Numerical a f R) :
    Nonempty (Solution a f R) := p.safe.solution (p.safe.bounds p.domain n)

end Contour.Torus.Iterated.Fitted.Outside

