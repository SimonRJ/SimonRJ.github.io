import Contour.QuantPairGradient

/-! The logarithmic pair main term to second order. The factor
A/B grows, but (A/B)σ² stays bounded, so only one further factor
of σ is needed to pay the full cubic remainder. -/
noncomputable section
variable [Contour.Tilt.Setup]
open MeasureTheory Finset UnitAddTorus Real Metric
namespace Contour.Torus.Iterated.Fitted.Outside
open OPAC038 OPAC038.Torus OPAC038.Torus.Iterated OPAC038.Torus.Iterated.Fitted OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
open Coupled FittedReference

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

theorem pair_taylor_scalar {t : ℂ} (ht : ‖t‖ ≤ 1/2) :
    ‖Complex.log (1 - Complex.I*t) - (-Complex.I*t+t^2/2)‖ ≤ ‖t‖^3 := by
  have eq : Complex.logTaylor (2+1) (-Complex.I*t) = -Complex.I*t + t^2/2 := by
    rw [Complex.logTaylor_succ,show (2:ℕ) = 1+1 from rfl,Complex.logTaylor_succ,
        show (1:ℕ) = 0+1 from rfl,Complex.logTaylor_succ,Complex.logTaylor_zero]
    norm_num
    ring_nf
    rw [Complex.I_sq]
    ring
  have l : ‖-Complex.I*t‖ = ‖t‖ := by rw [norm_mul,norm_neg,Complex.norm_I,one_mul]
  have h := Complex.norm_log_sub_logTaylor_le 2 (show ‖-Complex.I*t‖ < 1 by linarith)
  rw [l,eq,neg_mul,← sub_eq_add_neg] at h
  have t2 : (1-‖t‖)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div,div_le_iff₀ (by linarith)]
    linarith
  norm_num at h
  rw [neg_mul]
  linarith only [h,mul_le_mul_of_nonneg_left t2 (pow_nonneg (norm_nonneg t) 3),
    pow_nonneg (norm_nonneg t) 3]

theorem pair_scale_sq (a : Sample) (i : Fin a.tail.length) :
    ((laterBefore a i:ℝ)/laterDim a i) * laterSigma a widthJ i ^ 2 ≤ 2*lam := by
  have p : 0 < (laterBefore a i:ℝ) := by exact_mod_cast (laterRank a i).1
  have b : 0 < (laterDim a i:ℝ) := by exact_mod_cast (laterRank a i).2.1
  have low := (laterRatio_bounds a i).1
  rw [laterRatio,le_div_iff₀ p] at low
  rw [div_mul_eq_mul_div,div_le_iff₀ b]
  linarith only [mul_le_mul_of_nonneg_left (laterSigma_step a i).2 p.le,mul_le_mul_of_nonneg_left low lam_pos.le]

def pairQuadratic (a : Sample) (i : Fin a.tail.length) (z : ℂ) : ℂ :=
  let t := (laterSigma a widthJ i:ℂ)*z
  (laterBefore a i:ℂ) / (laterDim a i:ℂ) * (-Complex.I * t + t^2/2)

theorem fitted_pair_taylor (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ (i : Fin a.tail.length) (z : ℂ), ‖z‖ ≤ 40*R →
      ‖fittedPairMain a i.succ z - pairQuadratic a i z‖ ≤ 1/32 := by
  have r : 1 ≤ 40*R := by linarith
  have rp : 0 < 40*R := by linarith
  obtain ⟨m,hm⟩ := laterSigma_small (show 0 < 1/(10000*lam*(40*R)^3) by have := lam_pos; positivity)
  refine ⟨m,?_⟩
  intro a ha i z hz
  let σ := laterSigma a widthJ i
  have ps : 0 < σ := (laterSigma_step a i).1
  have lp := lam_pos
  have b : σ * (40*R)^3 ≤ 1/(10000*lam) := by
    have u := (lt_div_iff₀ (by positivity)).mp (hm a ha i)
    unfold σ
    rw [le_div_iff₀ (by positivity)]
    linarith only [u]
  have c : σ * (40*R) ≤ 1/2 := by
    have p : 40*R ≤ (40*R)^3 := by exact le_self_pow₀ r (by norm_num)
    have k : 1/(10000*lam) ≤ 1/2 := by
      apply one_div_le_one_div_of_le (by norm_num)
      linarith only [lam_low]
    linarith only [b,k,mul_le_mul_of_nonneg_left p ps.le]
  let t := (σ:ℂ)*z
  have ht : ‖t‖ ≤ σ*(40*R) := by
    unfold t
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ps]
    exact mul_le_mul_of_nonneg_left hz ps.le
  rw [fittedPairMain_later,mul_assoc Complex.I,pairQuadratic]
  rw [← mul_sub,norm_mul,norm_div,Complex.norm_natCast,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left ((pair_taylor_scalar (ht.trans c)).trans
    (pow_le_pow_left₀ (norm_nonneg _) ht 3)) (by positivity :
      0 ≤ (laterBefore a i:ℝ)/laterDim a i)).trans ?_
  have w := mul_le_mul (show ((laterBefore a i:ℝ)/laterDim a i)*σ^2 ≤ 2*lam from
    pair_scale_sq a i) b (by positivity) (by positivity)
  have e : 2*lam*(1/(10000*lam)) = 1/5000 := by
    rw [mul_one_div,div_eq_div_iff (by positivity) (by norm_num)]; ring
  linarith only [w,e]

end Contour.Torus.Iterated.Fitted.Outside

