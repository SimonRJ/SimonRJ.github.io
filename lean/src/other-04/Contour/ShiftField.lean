import Contour.ShiftFrame
import Contour.ShiftDepth

/-!
## Geometric data of the shifted contour

The choice of inliers, the top shifts and the actual later nodes are all
determined by the point of the torus. The later reference nodes may be
chosen separately, subject to the same depth limit. In the wide region
every label of the first block is replaced.
-/
noncomputable section
variable [Contour.Tilt.Setup]
open Real Finset UnitAddTorus
namespace Contour.Shift
open OPAC038
open Torus Tilt Tilt.Sweep Tilt.Growth WindowLaw Outlier Clipped

variable {N m d n M u x y : ℕ} {H R : ℝ} {t : List ℕ}

def retained (R : ℝ) (V : T N) : Finset (Fin N) :=
  if rad V ≤ R/16 then inside R V else ∅

section
variable (S : Sampling d n M) (hn : Saddle.startBlock M ≤ m)
    (len : (Saddle.startBlock M::t).sum = m) (hr : m - Saddle.startBlock M ≤ M)
    (c : Cut (radius M H)) {F : Fin m → UnitAddCircle → ℂ}
    (small : ∀ j : Fin (Saddle.startBlock M), ∀ z,
      ‖F (Fin.castLE hn j) z‖ ≤ radius M H/1000000)
    (common : ∀ i j : Fin (Saddle.startBlock M), F (Fin.castLE hn i) 0 = F (Fin.castLE hn j) 0)
    (later : ∀ j z, ‖F (rear hn j) z‖ ≤
      Pivot.depth M (Saddle.startBlock M::t) (rear hn j) / (8*π))
    (U : T m) (Z : Fin (m-Saddle.startBlock M) → ℂ)
    (hz : ∀ j, ‖Z j‖ ≤ exp (-(3*(rt M)^(-(2:ℝ)/3)/4)))

end

end Contour.Shift
