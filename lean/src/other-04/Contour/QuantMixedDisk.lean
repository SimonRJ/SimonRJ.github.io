import Contour.QuantMixedDirect
import Contour.QuantSeriesJet
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Joint holomorphy and uniform control of the mixed power kernel
    after the actual block displacement. -/
noncomputable section
variable [Contour.Tilt.Setup]
open Real Finset MeasureTheory Metric
namespace Contour.Torus.Iterated.Fitted.Outside
open OPAC038 OPAC038.Torus OPAC038.Torus.Iterated OPAC038.Torus.Iterated.Fitted OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep Tilt.Growth Tilt.Moments WindowLaw Coupled Spin

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

theorem transformed_bound (hR : 10^6 ≤ R) (U : Fields a R) (i : Index a) {z : ℂ}
    (hz : z ∈ closedBall 0 (4*R)) : ‖FiniteSource.node U.u i z‖ ≤ 40*R := by
  have b : ‖Coupled.ext (U.u i) z‖ ≤ 1/4 :=
    (Coupled.ext_norm _ _).trans ((norm_le_pi_norm U.u i).trans U.bound)
  have h := mem_closedBall_zero_iff.mp hz
  exact (norm_add_le _ _).trans (by linarith only [hR,b,h])

theorem transformed_analytic (hR : 10^6 ≤ R) (U : Fields a R) (i : Index a) {z : ℂ}
    (hz : z ∈ closedBall 0 (4*R)) :
    AnalyticAt ℂ (FiniteSource.node U.u i) z := by
  have hz' : z ∈ ball (0:ℂ) (16*R) :=
    mem_ball_zero_iff.mpr (by linarith only [mem_closedBall_zero_iff.mp hz,hR])
  have ha : AnalyticAt ℂ (Coupled.ext (U.u i)) z :=
    (U.holo i).differentiableOn.analyticAt (isOpen_ball.mem_nhds hz')
  exact analyticAt_id.add ha

end Contour.Torus.Iterated.Fitted.Outside

