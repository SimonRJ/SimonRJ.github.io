import Contour.SliceSeries
import Contour.AnalyticHeights

/-!
Calibration at the cutoff actually used in the sampling tests. The
bound is uniform in the selected profile. There is no limit hypothesis.
-/
noncomputable section
variable [Contour.Tilt.Setup]
open Real Finset
namespace Contour.Tilt.Sweep.ScaleSum
open OPAC038 OPAC038.Tilt
open Singletons

theorem elementary_cut (d : ℕ) :
    20 * (scale d)^3 * (1+(82+48*d)) < 2^(82+48*d) := by
  have h : 1+(82+48*d) ≤ 2^(d+7) := by
    induction d with
    | zero => norm_num
    | succ d ih =>
      rw [show d+1+7 = (d+7)+1 by omega,pow_succ]
      omega
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ h)
  refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 20
    (Nat.pow_le_pow_left (scale_high d) 3))) ?_
  rw [← pow_mul, mul_assoc, ← pow_add]
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by decide : 20 < 2^5) (by positivity))
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem cutoff_penalty (d : ℕ) :
    2*(scale d:ℝ)*penalty (scale d) (Moments.cutoff d) < 1/(8*(scale d:ℝ)+2) := by
  let L := (scale d:ℝ)
  let a := 82+48*d
  have hL : 1 ≤ L := by
    unfold L
    exact_mod_cast (show 1 ≤ scale d from scale_pos d)
  have p : 0 < L := by linarith only [hL]
  have t : (Moments.cutoff d:ℝ) = L*(a:ℝ) := by
    unfold Moments.cutoff L a;push_cast;ring
  have h : 20*L^3*(1+(a:ℝ)) < exp (a:ℝ) := by
    have j : 20*L^3*(1+(a:ℝ)) < (2:ℝ)^a := by
      unfold L a
      exact_mod_cast elementary_cut d
    apply j.trans_le
    rw [← mul_one (a:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp 1]) _
  change 2*L*(exp (-((Moments.cutoff d:ℝ)/L))*(L+Moments.cutoff d)) < 1/(8*L+2)
  rw [t,mul_div_cancel_left₀ _ p.ne',Real.exp_neg,lt_div_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_left _ (exp_pos (a:ℝ)).le
  rw [mul_one]
  apply lt_of_le_of_lt _ h
  have q := mul_le_mul_of_nonneg_left (by linarith only [hL] : 8*L+2 ≤ 10*L)
    (by positivity : 0 ≤ 2*L*(L+L*(a:ℝ)))
  calc
    _ = 2*L*(L+L*(a:ℝ))*(8*L+2) := by field_simp
    _ ≤ _ := q
    _ = _ := by ring

theorem geometric_calibration (d : ℕ) :
    0 ≤ (scale d:ℝ)*(π^2/6) - partialMean (scale d) (Moments.cutoff d) ∧
    (scale d:ℝ)*(π^2/6) - partialMean (scale d) (Moments.cutoff d) < 1 := by
  have p : 0 < scale d := scale_pos d
  refine ⟨sub_nonneg.mpr (mean_le _ p),?_⟩
  have h := mean_lower (Moments.cutoff d) (2*scale d) p (by omega)
  push_cast at h
  have e : (scale d:ℝ)/(2*(scale d:ℝ)+1/2) + 2*(scale d:ℝ)*(1/(4*(scale d:ℝ)))
      + 1/(8*(scale d:ℝ)+2) = 1 := by
    field_simp
    ring
  linarith only [h,e,cutoff_penalty d]

def errorBound (d M : ℕ) :=
  ((rt M) + Moments.error d + scale d) /
    (Saddle.alpha * ((rt M) + Saddle.alpha * scale d))

theorem fitted_calibration {d n M : ℕ} {f : ℕ → ℕ} (S : Sampling d n M)
    (hf : Profile n f) (g : Estimates d f) :
    |(scale d:ℝ) - rt M/Saddle.alpha| < errorBound d M := by
  have p : (0:ℝ) < scale d := by exact_mod_cast scale_pos d
  obtain ⟨a,b⟩ := Saddle.alpha_bounds
  have r := rt_nonneg M
  have ap : 0 < Saddle.alpha := by linarith only [a]
  refine lt_of_le_of_lt S.near ?_
  rw [errorBound,lt_div_iff₀ (mul_pos ap (by positivity))]
  have u : Saddle.alpha*(rt M+Saddle.alpha*scale d) ≤ 9*scale d := by
    have x := mul_le_mul_of_nonneg_right b p.le
    have y := mul_le_mul b (add_le_add S.rt_upper x) (by positivity) (by norm_num)
    linarith only [y,p]
  have c : (col:ℝ)+1 ≤ √(Moments.cutoff d:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    have t : (col+1)^2 ≤ Moments.cutoff d := by
      have h1 : col+1 ≤ 2^(d/40+1) := by
        have := S.col_le
        have : 1 ≤ 2^(d/40) := Nat.one_le_two_pow
        rw [pow_succ]; omega
      refine (Nat.pow_le_pow_left h1 2).trans ?_
      rw [← pow_mul]
      refine (Nat.pow_le_pow_right (by decide) (by have := S.big; omega)).trans
        ((scale_low d).trans (Nat.le_mul_of_pos_right _ (by omega : 0<82+48*d)))
    exact_mod_cast t
  have f : (81:ℝ) ≤ factor d := by unfold factor; linarith only [Nat.cast_nonneg (α:=ℝ) d]
  have e : (scale d:ℝ)*((col:ℝ)+1)*81 ≤ Moments.error d := by
    unfold Moments.error
    exact mul_le_mul (mul_le_mul_of_nonneg_left c p.le) f (by norm_num) (by positivity)
  have q := mul_le_mul_of_nonneg_left u (by positivity : (0:ℝ) ≤ col+1)
  linarith only [q,e,p,r,mul_nonneg p.le (by positivity : (0:ℝ) ≤ (col:ℝ)+1)]

end Contour.Tilt.Sweep.ScaleSum
