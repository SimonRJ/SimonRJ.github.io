import Contour.QuantRateWall

/-! The top Jacobian in the active coordinates, with the missing trace
coordinate restored before evaluating the derivatives. -/
noncomputable section
variable [Contour.Tilt.Setup]
open MeasureTheory Finset Metric
namespace Contour.Torus.Iterated.Fitted.Outside
open OPAC038 OPAC038.Torus OPAC038.Torus.Iterated OPAC038.Torus.Iterated.Fitted OPAC038.Torus.Iterated.Fitted.Outside
open Shift Spin Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled TransportFix
open Compact.Slice Stage.Volume
variable {a : Sample} {R t C : ℝ} {D : Angles a} {z : Product a}

def topDerivs (U : Fields a R) (z : Product a) (k : Fin (topDim a + 1)) : ℂ :=
  deriv (Coupled.ext (U.u (first a))) (restorePair (0,z (first a)) k : ℂ)

theorem top_derivs_rate (hR : 10^6 ≤ R) (U : Fields a R)
    (hu : ‖U.u (first a)‖ ≤ C * step a.M^2)
    (ht : 0 < t) (hb : D.b = t*R) (hz : active D R t z) (k : Fin (topDim a+1)) :
    ‖topDerivs U z k‖ ≤ C * step a.M^2 / 2 := by
  have e := coords_first a (byBlock a) (coords a (byBlock a) z).1 (coords a (byBlock a) z).2
  simp only [Prod.mk.eta,MeasurableEquiv.symm_apply_apply] at e
  have hx : z (first a) ∈ sectionBox (topDim a) R := by
    rw [e]; exact (trace_boxes D ht hb).2 hz.2.1
  apply top_deriv_rate hR U hu
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact (cube_iff.mp hx k).trans (by linarith)

end Contour.Torus.Iterated.Fitted.Outside
