import Contour.QuantRateAverage
import Contour.QuantRatePowerJet

/-! Uniform zero-field power gradient of later blocks through cubic order. -/
noncomputable section
variable [Contour.Tilt.Setup]
open Real Finset
namespace Contour.Torus.Iterated.Fitted.Outside
open OPAC038 OPAC038.Torus OPAC038.Torus.Iterated OPAC038.Torus.Iterated.Fitted OPAC038.Torus.Iterated.Fitted.Outside
open Shift Spin Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled FittedReference

theorem power_cubic (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ a : Sample, m ≤ a.M →
      Cap (WindowLaw.rank a.row) a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → ∀ i : Fin a.tail.length,
      ∃ c : ℂ, ‖c‖^2 ≤ C * step a.M ∧ ∀ z : ℂ, ‖z‖ ≤ 40*R →
        let s := fittedSource a f
        ‖(∑ k, s.num k i.succ z / s.P (laws a R) (0 : Index a → Disk R) k) -
          powerJet a f i z - c*z^3‖ ≤ C * step a.M := by
  have hp : 0 < 40 * R := by linarith only [hR]
  obtain ⟨m,h⟩ := later_denominator_rate R hR
  obtain ⟨n,v⟩ := laterSigma_small (show 0 < (1/8)/(40*R) by positivity)
  have lp := lam_pos
  let A := 800*lam*(40*R+1)^2 + 1
  let B := 691200*lam^2*(40*R)^4
  have ha : 0 < A := by unfold A; positivity
  have hb : 0 < B := by unfold B; positivity
  refine ⟨163840000*lam^3 + (A+B),by positivity,m+n,?_⟩
  intro a hm bd f hf reg i
  have st := (step_small (Saddle.initial a.h) a.S).1
  have hs := ((lt_div_iff₀ hp).mp (v a (by omega) i)).le
  have hs' : laterSigma a widthJ i ≤ 1/8 :=
    (le_mul_of_one_le_right (laterSigma_step a i).1.le (by linarith only [hR] : 1 ≤ 40*R)).trans hs
  refine ⟨powerCubic a f i,(powerCubic_bound reg i hs').trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) st.le),?_⟩
  intro z hz s
  have h₁ := h a (by omega) bd f hf reg i.succ (Fin.succ_ne_zero i) z hz
  have h₂ := powerCubic_remainder reg i hp hz hs
  let W := ∑ k, s.num k i.succ z
  have tri (x y c : ℂ) : ‖x-y-c‖ ≤ ‖x-W‖ + ‖W-y-c‖ := by
    rw [show x-y-c = x-W + (W-y-c) by abel]
    exact norm_add_le _ _
  refine (tri _ _ _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) st.le

end Contour.Torus.Iterated.Fitted.Outside

