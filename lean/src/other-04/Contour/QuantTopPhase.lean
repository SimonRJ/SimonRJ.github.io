import Contour.QuantTopKernel
import Contour.QuantTopAligned

/-! The loss from replacing the aligned top mass by one must be
little-o of the top frequency, to allow summing first-order errors
against the second moment. -/
noncomputable section
variable [Contour.Tilt.Setup]
open Real Finset
namespace Contour.Torus.Iterated.Fitted.Outside
open OPAC038 OPAC038.Torus OPAC038.Torus.Iterated OPAC038.Torus.Iterated.Fitted OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep WindowLaw Coupled FittedReference
namespace TopKernel
variable {a : Sample} {f : ℕ → ℕ}

theorem root_high {C : ℝ} (hc : 0 < C) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ k, standard a.M < k →
      C * √(rt a.M) ≤ k := by
  obtain ⟨m,hm⟩ := exists_nat_gt (C^10)
  refine ⟨m,?_⟩
  intro a h k hk
  have mp : 1 ≤ (rt a.M) := by exact_mod_cast rt_le (show 1 ≤ a.M by have := big_M a.S;omega)
  have mq := rt_nonneg a.M
  have kg : (rt a.M)^4 ≤ (k:ℝ)^5 := by
    exact (standard_real (big_M a.S)).1.trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hk.le) 5)
  have c : C^10 ≤ (rt a.M)^3 :=
    hm.le.trans ((rt_le h).trans (le_self_pow₀ mp (by decide)))
  apply le_of_pow_le_pow_left₀ (by decide : 10 ≠ 0) (Nat.cast_nonneg _)
  rw [mul_pow,show (√(rt a.M))^10 = (rt a.M)^5 by rw [show (10:ℕ) = 2*5 by decide,pow_mul,sq_sqrt mq]]
  calc
    _ ≤ (rt a.M)^3 * (rt a.M)^5 := mul_le_mul_of_nonneg_right c (by positivity)
    _ = ((rt a.M)^4)^2 := by ring
    _ ≤ ((k:ℝ)^5)^2 := pow_le_pow_left₀ (by positivity) kg 2
    _ = _ := by ring

theorem width_floor (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f) :
    1 ≤ topTau a f * (128 * ((rt a.M) * √(rt a.M))) := by
  have lo : 1 ≤ (N a:ℝ) := by exact_mod_cast (fitted_size_pos a (first a))
  have m0 := rt_nonneg a.M
  have b : √(topMoment a f) ≤ 128 * ((rt a.M) * √(rt a.M)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (topMoment_pos hf reg).le,mul_pow,mul_pow,sq_sqrt m0]
    linarith only [(topMoment_bounds hf reg).2, pow_nonneg m0 3]
  rw [topTau,div_mul_eq_mul_div,le_div_iff₀ (Real.sqrt_pos.mpr (topMoment_pos hf reg)),one_mul]
  exact b.trans (le_mul_of_one_le_left (by positivity) lo)

theorem high_phase_large {C : ℝ} (hc : 0 < C) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → ∀ p : ↥(powers a f), standard a.M < p.val →
        C ≤ phase p * rt a.M := by
  obtain ⟨m,hm⟩ := root_high (show 0 < C*128 by positivity)
  refine ⟨m,?_⟩
  intro a h f hf reg p hp
  have t := hm a h p.val hp
  have n : 0 ≤ topTau a f := by unfold topTau; positivity
  rw [phase]
  linarith only [mul_le_mul_of_nonneg_left (width_floor hf reg) hc.le,
    mul_le_mul_of_nonneg_right t (mul_nonneg n (rt_nonneg a.M))]

theorem high_near {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → ∀ p : ↥(powers a f), standard a.M < p.val →
        |ratio p - 1| ≤ ε * phase p := by
  obtain ⟨m,hm⟩ := high_phase_large (show 0 < 15^15/ε by positivity)
  refine ⟨m,?_⟩
  intro a h f hf reg p hp
  have mp : 0 < (rt a.M) := rt_pos (by have := big_M a.S;omega)
  have lo : 1 ≤ (N a:ℝ) := by exact_mod_cast (fitted_size_pos a (first a))
  have ht : (N a:ℝ) ≤ (fittedSource a f).aligned p := (fittedSource a f).aligned_top p rfl
  have pos := physical_aligned_pos p
  have b : (fittedSource a f).aligned p - N a ≤ ε * phase p := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (rt a.M)^2)
    refine (aligned_error a f p hp).trans ?_
    linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ he).mp (hm a h f hf reg p hp)) mp.le]
  rw [ratio,div_sub_one pos.ne',abs_div,abs_of_pos pos,
    abs_of_nonpos (sub_nonpos.mpr ht),neg_sub,div_le_iff₀ pos]
  exact b.trans (le_mul_of_one_le_right (mul_pos he (phase_pos hf reg p)).le (lo.trans ht))

end TopKernel
end Contour.Torus.Iterated.Fitted.Outside

