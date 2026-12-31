import Contour.TopWidth
import Contour.LaterWidth
import WidthIntegral

/-!
# Separation of the top width from all later widths

Here N is the first block size, A includes the entire first block and
B is the size of a later block. The estimates on the actual frequency
moment and the denominator of the width integral give
  τ₀² ≤ 2^18 N²/M³,    τᵢ² ≥ M^(-4/3) AB/M.
The same factor N occurs in A. This gives separation without a
lower bound for the ratio B/A.
-/
noncomputable section
variable [Contour.Tilt.Setup]
open Real Finset
namespace Contour.Torus.Iterated.Fitted.Outside
open OPAC038 OPAC038.Torus OPAC038.Torus.Iterated OPAC038.Torus.Iterated.Fitted OPAC038.Torus.Iterated.Fitted.Outside
open Shift Spin Tilt Tilt.Sweep WindowLaw

private theorem sep_constant (a : Sample) :
    262144*(col:ℝ)^2 ≤ (rt a.M)^((1:ℝ)/12) := by
  have mp : 0 < (rt a.M) := by
    exact rt_pos (by have := big_M a.S; omega)
  have m : 1 ≤ rt a.M := by
    exact_mod_cast rt_le (show 1 ≤ a.M by have := big_M a.S; omega)
  have t := Saddle.col_T a.S
  have c := col_one
  have b : 262144*(col:ℝ)^2 ≤ Saddle.T a.M^2 := by
    have := pow_le_pow_left₀ (by positivity) t 2
    linarith only [this,sq_nonneg (col:ℝ)]
  apply le_of_pow_le_pow_left₀ (by decide : 6 ≠ 0) (by positivity)
  rw [← Real.rpow_mul_natCast mp.le,show (1:ℝ)/12 * ↑(6:ℕ) = 1/2 by norm_num]
  refine (pow_le_pow_left₀ (by positivity) b 6).trans ?_
  rw [← pow_mul]
  exact (Shift.twelve a.h a.S).trans (Real.rpow_le_rpow_of_exponent_le m (by norm_num))

private theorem sep_arith {M n K : ℝ} (mp : 0 < M) (np : 0 ≤ n) (kp : 0 < K)
    (ns : n ≤ √M) (c : K ≤ M^((1:ℝ)/12)) :
    (M^((1:ℝ)/24))^2 * (n^2/(M^3/K)) ≤ (M^(-(2:ℝ)/3))^2 * (n/M) := by
  rw [Real.sqrt_eq_rpow] at ns
  have hr : (M^((1:ℝ)/24))^2 * (K * n) ≤ (M^(-(2:ℝ)/3))^2 * M^2 := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul c ns np (by positivity))
      (sq_nonneg (M^((1:ℝ)/24)))).trans_eq ?_
    rw [← Real.rpow_mul_natCast mp.le,← Real.rpow_mul_natCast mp.le,
        ← Real.rpow_natCast M 2,← Real.rpow_add mp,← Real.rpow_add mp,← Real.rpow_add mp]
    congr 1
    norm_num
  calc
    _ = ((M^((1:ℝ)/24))^2 * (K * n)) * (n/M^3) := by field_simp; ring
    _ ≤ ((M^(-(2:ℝ)/3))^2 * M^2) * (n/M^3) :=
      mul_le_mul_of_nonneg_right hr (by positivity)
    _ = _ := by field_simp; ring

variable {a : Sample} {f : ℕ → ℕ}

theorem topMoment_floor (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f) :
    (rt a.M)^3/(262144*(col:ℝ)^2) ≤ topMoment a f := by
  have cp : (0:ℝ) < (col:ℝ)^2 := pow_pos (by exact_mod_cast col_pos) 2
  rw [← div_div,div_le_iff₀ cp,mul_comm]
  exact (topMoment_bounds hf reg).1

theorem topTurns_separation (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (bd : Cap (WindowLaw.rank a.row) a.M) (i : Fin a.tail.length) :
    (rt a.M)^((1:ℝ)/24) * topTurns a f ≤ laterTurns a widthJ i := by
  have mo : 1 ≤ (rt a.M) := by
    exact_mod_cast rt_le (show 1 ≤ a.M by have := big_M a.S; omega)
  have mp : 0 < (rt a.M) := by linarith only [mo]
  have ns : (N a:ℝ) ≤ √(rt a.M) := by
    apply (Real.le_sqrt (by positivity) mp.le).mpr
    rw [sq]
    refine le_trans ?_ (rt_low a.M)
    exact_mod_cast (Nat.mul_le_mul a.front a.front).trans a.fit.upper
  have ne : (N a:ℝ) ≤ (laterBefore a i:ℝ) := by
    exact_mod_cast (Nat.le_add_right (N a) (a.tail.take i.val).sum)
  have bo : 1 ≤ (laterDim a i:ℝ) := by exact_mod_cast (laterRank a i).2.1
  have ab : (N a:ℝ) ≤ (laterBefore a i:ℝ) * laterDim a i :=
    ne.trans (le_mul_of_one_le_right (by positivity) bo)
  have sd := (laterSigma_bounds a i widthJ widthJ_bounds bd).2.1
  have ss : (N a:ℝ) / rt a.M ≤ (laterSigma a widthJ i)^2 :=
    (div_le_div_of_nonneg_right ab mp.le).trans sd
  have dz : (rt a.M)^(-(2:ℝ)/3) ≤ laterDepth a i :=
    (Saddle.radii (L:=a.tail.length) (l:=i.val+1) mo (by omega) i.isLt).1
  have dp : 0 ≤ laterDepth a i := (laterDepth_bounds a i).1
  have sp : 0 ≤ laterSigma a widthJ i := Real.sqrt_nonneg _
  have mh := topMoment_pos hf reg
  rw [topTurns,laterTurns,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  apply le_of_sq_le_sq _ (mul_nonneg dp sp)
  rw [mul_pow,mul_pow,topTau,div_pow,Real.sq_sqrt mh.le]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
    (sq_nonneg (N a:ℝ)) (by have := col_pos; positivity) (topMoment_floor hf reg))
    (sq_nonneg _)).trans ?_
  exact (sep_arith mp (by positivity) (by have := col_pos; positivity) ns (sep_constant a)).trans
    (mul_le_mul (pow_le_pow_left₀ (by positivity) dz 2) ss (by positivity) (sq_nonneg _))

theorem topTurns_le_later (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (bd : Cap (WindowLaw.rank a.row) a.M) (i : Fin a.tail.length) :
    topTurns a f ≤ laterTurns a widthJ i := by
  have mo : 1 ≤ (rt a.M) := by
    exact_mod_cast rt_le (show 1 ≤ a.M by have := big_M a.S; omega)
  exact (le_mul_of_one_le_left (topTurns_bounds hf reg).1.le
    (Real.one_le_rpow mo (by norm_num : 0 ≤ (1:ℝ)/24))).trans
      (topTurns_separation hf reg bd i)

end Contour.Torus.Iterated.Fitted.Outside

