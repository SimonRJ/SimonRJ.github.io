import Contour.QuantTopGradient
import Contour.QuantLogPhase

/-! The top rank absorbs the square of the inverse step. This factor
comes from keeping the full denominator in the high-band comparison
with the aligned trace. -/
noncomputable section
variable [Contour.Tilt.Setup]
open Real Finset
namespace Contour.Torus.Iterated.Fitted.Outside
open OPAC038 OPAC038.Torus OPAC038.Torus.Iterated OPAC038.Torus.Iterated.Fitted OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled FittedReference

namespace TopKernel

theorem low_scale_rate (a : Sample) : 1024*col/Saddle.T a.M ≤ step a.M ^ 2 := by
  obtain ⟨hc,he,hw⟩ := Saddle.cube_facts (Saddle.large a.h a.S)
  rw [div_le_iff₀ (by linarith only [a.large] : 0 < Saddle.T a.M),← he,pow_succ (Saddle.cube a.M) 2,
    ← mul_assoc,← mul_pow,hw,one_pow,one_mul]
  exact Saddle.col_cube a.S

theorem rank_rate (a : Sample) : 1 ≤ step a.M ^ 2 * N a := by
  have hl := Saddle.large a.h a.S
  obtain ⟨hc,he,hw⟩ := Saddle.cube_facts hl
  have mp : 1 ≤ (rt a.M) := by exact_mod_cast rt_le (show 1 ≤ a.M by have := big_M a.S;omega)
  have tp : 0 < Saddle.T a.M := by linarith only [hl]
  have b : Saddle.T a.M^6 ≤ √(rt a.M) := by
    rw [Real.sqrt_eq_rpow]
    exact (Saddle.scale_power hl (by linarith only [mp])).trans
      (Real.rpow_le_rpow_of_exponent_le mp (by norm_num))
  have h : 2 * (Saddle.cube a.M)^2 ≤ Saddle.T a.M := by
    rw [← he,pow_succ' (Saddle.cube a.M) 2]
    exact mul_le_mul_of_nonneg_right (by linarith only [hc]) (sq_nonneg _)
  have k : (Saddle.cube a.M)^2 ≤ N a := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < 2 * (Saddle.T a.M)^5)
    apply le_trans _ (b.trans (Saddle.first_room a.h a.S).2.2)
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (Saddle.T a.M)^5 by positivity)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left k (sq_nonneg _))
  rw [← mul_pow,hw,one_pow]

theorem high_near_rate :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → ∀ p : ↥(powers a f), standard a.M < p.val →
        |ratio p - 1| ≤ step a.M^2 * phase p := by
  obtain ⟨m,hm⟩ := high_phase_large (show (0:ℝ) < 15^15 by positivity)
  refine ⟨m,?_⟩
  intro a h f hf reg p hp
  have mp : 0 < (rt a.M) := rt_pos (by have := big_M a.S;omega)
  have ht : (N a:ℝ) ≤ (fittedSource a f).aligned p := (fittedSource a f).aligned_top p rfl
  have pos := physical_aligned_pos p
  have b : (fittedSource a f).aligned p - N a ≤ phase p := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (rt a.M)^2)
    refine (aligned_error a f p hp).trans ?_
    linarith only [mul_le_mul_of_nonneg_left (hm a h f hf reg p hp) mp.le]
  rw [ratio,div_sub_one pos.ne',abs_div,abs_of_pos pos,
    abs_of_nonpos (sub_nonpos.mpr ht),neg_sub,div_le_iff₀ pos,mul_comm _ (phase p),mul_assoc]
  exact b.trans (le_mul_of_one_le_right (phase_pos hf reg p).le
    ((rank_rate a).trans (mul_le_mul_of_nonneg_left ht (sq_nonneg _))))

theorem first_low_rate {a : Sample} {f : ℕ → ℕ}
    (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f) :
    ∑ p : ↥(powers a f), (if standard a.M < p.val then (0:ℝ) else firstMass p) ≤ step a.M^2 := by
  have z : 0 ≤ topTau a f := by unfold topTau; positivity
  refine le_trans ?_ ((top_first_small hf reg).trans (low_scale_rate a))
  have x := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((top_low_degree a f).trans (Shift.degree_low a.h a.S reg.estimates)) z)
    (sq_nonneg (N a:ℝ))
  rw [sum_mul,sum_div] at x
  refine le_trans (sum_le_sum ?_) x
  intro p _
  split <;> simp [*,firstMass,phase,mul_assoc]

end TopKernel
end Contour.Torus.Iterated.Fitted.Outside
