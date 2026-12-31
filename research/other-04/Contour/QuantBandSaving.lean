import Contour.QuantBands
import Contour.QuantTransfer

/-! Reserve half the angular gain. The remaining half pays the
later deletion budget including the first-failure case. -/
noncomputable section
variable [Contour.Tilt.Setup]
open MeasureTheory Finset UnitAddTorus Real Metric
namespace Contour.Torus.Iterated.Fitted.Outside
open OPAC038 OPAC038.Torus OPAC038.Torus.Iterated OPAC038.Torus.Iterated.Fitted OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled FittedReference
variable {a : Sample} {f : ℕ → ℕ}


theorem Geometry.exterior_price (g : Geometry a) (x : Circles a)
    (he : pack a x ∈ g.coreᶜ) : 1 ≤ Iterated.price (a:=a) (g.deleted x) := by
  have ne : g.deleted x ≠ ∅ := fun e => he ((empty_iff g.D g.radii _).mp e)
  obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr ne
  have h : 1 ≤ (Labels.size a.fittedPlan.ks j:ℝ) := by
    exact_mod_cast (show 1 ≤ a.fittedPlan.ks.get j.1 from
      (show 1 ≤ 16 by decide).trans (a.all_large (List.get_mem _ _)))
  exact h.trans (single_le_sum (f:=fun i => (Labels.size a.fittedPlan.ks i:ℝ))
    (fun _ _ => Nat.cast_nonneg _) hj)

theorem band_scalar {R M N b X Y G : ℝ}
    (hr : Tilt.rad ≤ R) (hm : 1 ≤ M) (hn : 0 < N) (hb : 0 ≤ b)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (he : 1 ≤ X+Y)
    (h : (R/100)^2/4 * Y ≤ cst * G + (M/8)/N*b) :
    1/M - X*R^2/45035996273704960 - b*M/(112589990684262400*(col:ℝ)^4*N) - G ≤
      -(10^9*lam)*(X+Y) - G/2 := by
  have mp : 0 < M := by linarith
  have lp := lam_low
  have l0 := lam_pos
  have u := div_le_self (by norm_num : (0:ℝ) ≤ 1) hm
  have r := pow_le_pow_left₀ (show (0:ℝ) ≤ rad by linarith only [rad_low]) hr 2
  have q : 10^30*lam*200 ≤ rad^2 := by
    rw [show rad^2 = 10^30*lam*lam by unfold rad; ring]
    exact mul_le_mul_of_nonneg_left lp (by positivity)
  have cc : (col:ℝ) ≠ 0 := by exact_mod_cast col_pos.ne'
  have c : (M/8)/N*b ≤ 2*cst * (b*M/(112589990684262400*(col:ℝ)^4*N)) := by
    have e := mul_le_mul_of_nonneg_right cst_col (by positivity : 0 ≤ 2*(b*M/(112589990684262400*(col:ℝ)^4*N)))
    refine le_trans ?_ (e.trans_eq (by ring))
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_nonneg (mul_nonneg (mul_nonneg hb mp.le) hn.le) (sq_nonneg ((col:ℝ)^2))]
  have x := mul_le_mul_of_nonneg_left (q.trans r) hx
  have y : 25*10^8*lam*Y ≤ G + 2*(b*M/(112589990684262400*(col:ℝ)^4*N)) := by
    apply le_of_mul_le_mul_left _ cst_pos
    have e := mul_le_mul_of_nonneg_right r hy
    have w : rad^2*Y = 10^14*lam*cst*Y := by unfold rad cst; ring
    rw [w] at e
    linarith only [e,c,h]
  have z := mul_le_mul_of_nonneg_right lp hx
  have z' := mul_le_mul_of_nonneg_right lp hy
  linarith only [u,x,y,z,z',he,hx,hy]

namespace PreparedColumn
variable {R : ℝ} (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

def distant :=
  let g := p.safe.widths.geom U
  (Shift.farSet a.M (g.frameX x) (g.frameI x)).card

end PreparedColumn
end Contour.Torus.Iterated.Fitted.Outside

