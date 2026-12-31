import Contour.QuantFramePivot

/-! Keep the wide reserve at the actual centre even though its fitted
cap is different from the cap in the Fourier cost. -/
noncomputable section
variable [Contour.Tilt.Setup]
open Real Finset UnitAddTorus
namespace Contour.Torus.Iterated.Fitted.Outside
open OPAC038 OPAC038.Torus OPAC038.Torus.Iterated OPAC038.Torus.Iterated.Fitted OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Clipped Outlier Coupled

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}


open Bands Tilt.Moments

namespace ChartCap

theorem reserve_count {M n t k : ℕ} (S : Sampling (index t) n M)
    (g : Estimates (index t) f) (X : Fin k → ℝ) (hk : 0 < k) (b : ℕ)
    (best : ∀ j, (b:ℝ)/(1048576*(col:ℝ)^2) ≤ pivotScore M X j) :
    (b:ℝ)*rt M/(112589990684262400*(col:ℝ)^4*k) ≤ reserve (index t) (standard M) f X := by
  have np : 0 < (k:ℝ) := by exact_mod_cast hk
  have a (j i : Fin k) : rt M * cappedSquare M (pivotOffsets X j i) ≤
      1073741824 * (col:ℝ)^2 * cost (index t) (standard M) f (X i-X j) := by
    rw [← wrap_cost (index t) (standard M) f (X i-X j)]
    apply cap_to_cost S g
    rw [pivotOffsets,abs_rel]
    simpa using AddCircle.norm_le_half_period 1 (x:=((X i-X j : ℝ) : UnitAddCircle)) one_ne_zero
  have e (j : Fin k) : rt M * ((b:ℝ)/(1048576*(col:ℝ)^2)) ≤
      1073741824 * (col:ℝ)^2 * ∑ i, cost (index t) (standard M) f (X i-X j) := by
    apply (mul_le_mul_of_nonneg_left (best j) (rt_nonneg M)).trans
    unfold pivotScore
    rw [Finset.mul_sum, Finset.mul_sum]
    exact sum_le_sum (fun i _ => a j i)
  have z := sum_le_sum (s:=univ) (fun j _ => e j)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,sum_comm] at z
  rw [reserve_eq]
  simp_rw [← Finset.sum_div]
  have cp : 0 < (col:ℝ) := by exact_mod_cast col_pos
  have y := mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ 1048576*(col:ℝ)^2)
  rw [show 1048576*(col:ℝ)^2*((k:ℝ)*(rt M*((b:ℝ)/(1048576*(col:ℝ)^2)))) = (k:ℝ)*(rt M*b) by
    field_simp] at y
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left y np.le]

theorem high_wide {H : ℝ} {r : ℕ} (p : Frame a.M H r)
    (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (large : 10^10 ≤ H) (size : H ≤ Saddle.T a.M)
    (w : radius a.M H/16 < rad (turns p.X)) (eI : p.I = ∅) (et : p.t = 0) (eb : p.b = 0)
    (b : ℕ) (best : ∀ j, (b:ℝ)/(1048576*(col:ℝ)^2) ≤ pivotScore a.M p.X j) :
    p.actual (index a.u) f a.x ≤
      exp (highBill (a:=a) p - (b:ℝ)*rt a.M/(112589990684262400*(col:ℝ)^4*Saddle.startBlock a.M)) *
        p.reference (index a.u) f a.x := by
  have pn : 0 < Saddle.startBlock a.M := by unfold Saddle.startBlock; positivity
  have pos : 0 < H := by linarith only [large]
  have z := wide_saved a.h a.S hf reg large size p.X w p.s p.a
    p.mv.actualRad p.mv.actualArg p.hr (rescale p.s p.A) (rescale p.t p.B)
    (top_rescale pn a.h a.S pos size p.mv.actualRad p.depthA)
    (top_rescale pn a.h a.S pos size p.mv.refRad p.depthB)
  refine Frame.charged_transfer_with_gain p
    ((b:ℝ) * rt a.M / (112589990684262400*(col:ℝ)^4*Saddle.startBlock a.M))
    ?_ (degree_payment a.h a.S a.g a.fit hf reg.estimates pos p.mv)
  have ref : Outlier.replace p.X p.I = 0 := by ext i; simp [Outlier.replace,eI]
  have eq : liftShift (0 : Fin (Saddle.startBlock a.M) → ℝ) = 0 := by
    funext k i; simp [liftShift]
  have card : p.m = Saddle.startBlock a.M := by simp [Frame.m,eI]
  rw [ref,card,eI,← sq (Saddle.startBlock a.M:ℝ),et,eb,eq]
  rw [et] at z
  apply z.trans
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (band_nonneg _ _ _ _ _ _ _)
  apply add_le_add_right
  apply sub_le_sub_left
  exact reserve_count a.S reg.estimates p.X pn b best

end ChartCap
end Contour.Torus.Iterated.Fitted.Outside
