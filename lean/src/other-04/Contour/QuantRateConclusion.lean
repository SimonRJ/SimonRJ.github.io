import Contour.QuantRateRadial
import Contour.QuantRateDeficit
import Contour.QuantRateQuiet
import Contour.QuantRateAbsorb
import SchurCriterion
import Contour.Assembly

/-! OPAC-038. The chosen radius is fixed before the uniform constants,
the sample, the column, and the exterior configuration. All estimates
are now theorems. The final result has no contour hypothesis. -/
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

theorem fitted_suppression : UniformSuppression rad := by
  have hr : (10:ℝ)^6 ≤ rad := by linarith only [rad_low]
  have cap : rad ≤ Real.exp (100000*lam) := by
    have l := lam_low
    have u : lam ≤ exp lam := by linarith only [Real.add_one_le_exp lam]
    have v : (10:ℝ)^15 ≤ exp (99999*lam) := by
      have b : (10:ℝ)^4 ≤ exp 10000 := by linarith only [Real.add_one_le_exp 10000]
      have e := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10^4) b 10
      rw [← Real.exp_nat_mul] at e
      refine le_trans (le_trans (by norm_num) e) (Real.exp_le_exp.mpr ?_)
      push_cast
      linarith only [l]
    rw [show 100000*lam = 99999*lam+lam by ring,Real.exp_add]
    exact mul_le_mul v u lam_pos.le (exp_pos _).le
  exact suppression_of_costs _ le_rfl cap (radial_uniform _ hr)
    (savedTotal_uniform _ hr) (quiet_sum _ hr)

/-- Both estimates for the same source and the same physical scalar. -/
theorem equation29_uniform :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → Small a (chargeConstant C) →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
      ∀ (p : PreparedColumn a f rad) (s : Solution a f rad),
        let g := s.geometry p.safe.widths
        (∃ pieces : Pieces a, Slices f g.D C g.L g.t (normalization f s.U) g.scales pieces) ∧
        ∀ᵐ x : Circles a, pack a x ∈ g.coreᶜ →
          p.soft s.U x ≤
            exp (-7*Iterated.price (a:=a) (g.deleted x)) *
              (normalization f s.U * g.paddedProduct x) := by
  obtain ⟨C,hc,k,H⟩ := common_uniform rad (by linarith only [rad_low])
  obtain ⟨m,G⟩ := fitted_suppression
  refine ⟨C,hc,k+m,?_⟩
  intro a hm sm f hf reg p s g
  obtain ⟨⟨j,hj⟩,e⟩ := H a (by omega) f hf reg p s C le_rfl
  have out := s.exterior_of_suppression p.safe.widths p e (G a (by omega) f hf reg p s)
  have sl : Slices f g.D C g.L g.t (normalization f s.U) g.scales j.pieces := by
    rw [← hj]
    exact j.slices hc sm
  exact ⟨⟨j.pieces,sl⟩,g.padded_of_analytic (p.soft_injective s.U (p.safe.widths.first_three s.U).2.2) sl.scale
    (s.analytic_outside p.safe.widths hc sm out)⟩

end Contour.Torus.Iterated.Fitted.Outside

namespace Contour
open OPAC038
open Torus.Iterated.Fitted.Outside Equiv

end Contour

