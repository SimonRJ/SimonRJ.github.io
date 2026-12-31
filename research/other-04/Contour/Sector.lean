import Contour.Damping

/-!
# Integrating the bound and constructing a model from a narrow sector

For any measurable separated region we get a direct estimate of absolute
mass. A sufficient, still open comparison between the resulting bound,
a residual integral and a core integral is given by Sector.controlled.
-/
noncomputable section
variable [Contour.Tilt.Setup]
open Finset Real
namespace Contour.Tilt
open OPAC038 OPAC038.Tilt
open Singletons
open Chord
variable {d n M : ℕ} {f : ℕ → ℕ}

open MeasureTheory Torus Torus.Chart Torus.Spread Torus.Dominance WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

namespace Sector
open Damping

variable {r : ℕ}

theorem disc_cont (P : Param r) (ps : List Reflection.Pair) :
    Continuous (fun x => discriminant (P.radius x) ps x) := by
  exact continuous_list_prod (f:=fun p x => weyl (P.radius x) p x) ps
    (fun p _ => continuous_const.sub ((P.cont p.1 _).mul (P.cont p.2 _)))

theorem size_cont (P : Param r) (k : ℤ) :
    Continuous (fun x => Torus.S (P.radius x) k x) := by
  simp_rw [Spread.sum_form]
  exact continuous_finset_sum _ (fun i _ => P.cont i _)

variable {row ks : List ℕ}
end Sector

end Contour.Tilt
