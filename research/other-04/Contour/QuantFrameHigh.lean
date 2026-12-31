import Contour.QuantFrameNodes

/-! Physical high-band comparison. Its two suffix lists and all top
motions come directly from the fitted column. Only the distribution-free
far-count convention of Bands.FarCase remains visible. -/
noncomputable section
variable [Contour.Tilt.Setup]
open Real Finset UnitAddTorus
namespace Contour.Torus.Iterated.Fitted.Outside
open OPAC038 OPAC038.Torus OPAC038.Torus.Iterated OPAC038.Torus.Iterated.Fitted OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Clipped Outlier Coupled

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

open Bands

namespace PreparedColumn
variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

def highActual : ℝ :=
  let g := p.safe.widths.geom U
  scaledPairs (topTau a f) (g.frameX x) (p.frameRad U x) (p.frameArg U x) (g.frameI x) *
    topWeight (index a.u) (standard a.M) f a.x
      (g.frameX x) (p.frameRad U x) (p.frameArg U x) (p.laterA U x)

def highReference : ℝ :=
  let g := p.safe.widths.geom U
  topWeight (index a.u) (standard a.M) f a.x
    (Outlier.replace (g.frameX x) (g.frameI x))
    (Outlier.replace (p.frameRad U x) (g.frameI x))
    (Outlier.replace (p.frameArg U x) (g.frameI x)) (p.laterB U x)

def frameCost : ℝ :=
  let g := p.safe.widths.geom U
  1/(rt a.M) - (removed (a:=a) (g.deleted x) (first a):ℝ)*N a*R^2/45035996273704960

theorem actualFrame_m (hR : 10^15 ≤ R) (hf : Profile a.n f)
    (reg : Sweep.Regular (index a.u) a.M f) (hx : (p.safe.widths.geom U).FrameRegular x) :
    (p.actualFrame U x hR hf reg hx).m =
      removed (a:=a) ((p.safe.widths.geom U).deleted x) (first a) :=
  (p.safe.widths.geom U).frame_miss x

theorem highReference_nonneg : 0 ≤ p.highReference U x :=
  topWeight_nonneg _ _ _ _ _ _ _ _

end PreparedColumn

end Contour.Torus.Iterated.Fitted.Outside

