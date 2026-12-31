import Contour.ApplyPayment
import Contour.FittedBand

/-! Apply the paid angular test to a selected physical cell. Both shifts
and the denominator are allowed to vary with the angular coordinates. -/
noncomputable section
variable [Contour.Tilt.Setup]
open MeasureTheory Finset UnitAddTorus Real Metric
namespace Contour.Torus.Iterated.Fitted.Outside
open OPAC038 OPAC038.Torus OPAC038.Torus.Iterated OPAC038.Torus.Iterated.Fitted OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Arc Comparison Chord Coupled
variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

theorem laterDepth_large_gap (a : Sample) (i j : Fin a.tail.length) (h : i < j) :
    16384 * laterDepth a i ≤ laterDepth a j := by
  have t : a.tail = second a.M :: a.L := by
    simp [Sample.tail,Sample.fittedPlan,plan,Heights.shape]
  have room : 192*((a.tail.length:ℝ)+1) ≤ Saddle.T a.M := by
    rw [t,List.length_cons]
    exact Saddle.room a.h a.S a.g
  have mp : 0 < a.M := by have := big_M a.S; omega
  have rt_mp := rt_pos mp
  have mo : 1 ≤ (rt a.M) := by exact_mod_cast rt_le mp
  have pm : 0 < (rt a.M) := by positivity
  have scale : (16384:ℝ) ≤ (rt a.M)^(1/(3*((a.tail.length:ℝ)+1))) := by
    rw [Real.rpow_def_of_pos pm,← mul_div_assoc,mul_one]
    have g : 64 ≤ Saddle.T a.M/(3*((a.tail.length:ℝ)+1)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [room]
    unfold Saddle.T at g
    refine le_trans ?_ (Real.exp_le_exp.mpr g)
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 16+1) (Real.add_one_le_exp 16) 4
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    linarith only [h]
  have e : 16384 * laterDepth a i ≤ Saddle.delta a.M a.tail.length (i.val+1+1) := by
    simp only [laterDepth,Saddle.delta,Nat.succ_ne_zero,if_false,Nat.cast_add,Nat.cast_one]
    rw [add_div ((i.val:ℝ)+1) 1,← add_assoc,Real.rpow_add pm _ (1/(3*((a.tail.length:ℝ)+1))),
      mul_comm (16384:ℝ)]
    exact mul_le_mul_of_nonneg_left scale (by positivity)
  refine e.trans ?_
  simp only [laterDepth,Saddle.delta,Nat.succ_ne_zero,if_false]
  apply Real.rpow_le_rpow_of_exponent_le mo
  apply add_le_add (le_refl _)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (show i.val+1+1 ≤ j.val+1 by omega)


/-- Depths of different blocks differ by a factor depending on the tolerance. -/
theorem laterDepth_fine_gap (a : Sample) (i j : Fin a.tail.length) (h : i < j) :
    33 * laterDepth a i ≤ tol * laterDepth a j := by
  have t : a.tail = second a.M :: a.L := by
    simp [Sample.tail,Sample.fittedPlan,plan,Heights.shape]
  have room : Saddle.spread*((a.tail.length:ℝ)+1) ≤ Saddle.T a.M := by
    rw [t,List.length_cons]
    exact Saddle.room_wide a.h a.S a.g
  have mp : 0 < a.M := by have := big_M a.S; omega
  have rt_mp := rt_pos mp
  have sp := slk_pos
  have e := Saddle.stretch_by (L:=a.tail.length) (l:=i.val+1) (33/tol) mp (by omega) (by
    refine (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans room
    unfold Saddle.spread tol
    rw [show 3*(33/(slk/200)) = 19800/slk by field_simp; ring]
    linarith only [show 19800/slk ≤ 20000/slk by gcongr; norm_num])
  have k : Saddle.delta a.M a.tail.length (i.val+1+1) ≤ laterDepth a j := by
    have mo : 1 ≤ rt a.M := by exact_mod_cast rt_le (show 1 ≤ a.M by omega)
    simp only [laterDepth,Saddle.delta,Nat.succ_ne_zero,if_false]
    apply Real.rpow_le_rpow_of_exponent_le mo
    apply add_le_add (le_refl _)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (show i.val+1+1 ≤ j.val+1 by omega)
  have v := mul_le_mul_of_nonneg_left (e.trans k) tol_pos.le
  have q : tol*(33/tol*Saddle.delta a.M a.tail.length (i.val+1)) =
      33*Saddle.delta a.M a.tail.length (i.val+1) := by
    have := tol_pos
    field_simp
  rw [q] at v
  exact v

theorem separation_fine (a : Sample) (f : ℕ → ℕ) (i : Fin a.tail.length)
    (j : Index a) (h : j < i.succ) :
    33 * (fittedSource a f).depth j ≤ tol * laterDepth a i := by
  change Fin (a.tail.length + 1) at j
  induction j using Fin.cases with
  | zero =>
    change 33 * (0:ℝ) ≤ tol * laterDepth a i
    rw [mul_zero]
    exact mul_nonneg tol_pos.le (later_pos a i).le
  | succ j =>
    rw [depth_later]
    exact laterDepth_fine_gap a j i (Fin.succ_lt_succ_iff.mp h)

theorem scale_quiet (p : PreparedColumn a f R) (i : Fin a.tail.length)
    (j : Index a) (h : j ≤ i.succ) :
    (fittedSource a f).width j / 4 ≤ tol/8 * laterDepth a i := by
  have main (k : Fin a.tail.length) (hk : k ≤ i) :
      (fittedSource a f).width k.succ / 4 ≤ tol/8 * laterDepth a i := by
    have dl : laterDepth a k ≤ laterDepth a i := by
      rcases hk.eq_or_lt with eq|lt
      · rw [eq]
      · linarith only [laterDepth_half a k i lt,later_pos a i]
    linarith only [p.quiet k,mul_le_mul_of_nonneg_left dl tol_pos.le]
  change Fin (a.tail.length + 1) at j
  induction j using Fin.cases with
  | zero => exact (div_le_div_of_nonneg_right (p.safe.widths.rad_le i.succ)
      (by norm_num : (0:ℝ) ≤ 4)).trans (main i le_rfl)
  | succ j => exact main j (Fin.succ_le_succ_iff.mp h)

theorem separation_all (a : Sample) (f : ℕ → ℕ) (i : Fin a.tail.length)
    (j : Index a) (h : j < i.succ) :
    0 ≤ (fittedSource a f).depth j ∧ 16384 * (fittedSource a f).depth j ≤ laterDepth a i := by
  change Fin (a.tail.length + 1) at j
  induction j using Fin.cases with
  | zero =>
    change 0 ≤ (0:ℝ) ∧ 16384 * 0 ≤ laterDepth a i
    simpa using (later_pos a i).le
  | succ j =>
    rw [depth_later]
    exact ⟨(later_pos a j).le,laterDepth_large_gap a j i (Fin.succ_lt_succ_iff.mp h)⟩

theorem scale_tiny (p : PreparedColumn a f R) (i : Fin a.tail.length)
    (j : Index a) (h : j ≤ i.succ) :
    (fittedSource a f).width j / 4 ≤ laterDepth a i / 10000 := by
  have h₀ := p.safe.widths.large
  have main (k : Fin a.tail.length) (hk : k ≤ i) :
      (fittedSource a f).width k.succ / 4 ≤ laterDepth a i / 10000 := by
    have dl : laterDepth a k ≤ laterDepth a i := by
      rcases hk.eq_or_lt with eq|lt
      · rw [eq]
      · linarith only [laterDepth_half a k i lt,later_pos a i]
    have b := p.safe.hierarchy.widths k.succ (Fin.succ_ne_zero _)
    have pos := p.safe.widths.rad_pos.trans_le (p.safe.widths.rad_le k.succ)
    rw [FiniteSource.amplitude, depth_later, abs_of_pos pos] at b
    linarith only [b,dl,pos,mul_le_mul_of_nonneg_left h₀ pos.le]
  change Fin (a.tail.length + 1) at j
  induction j using Fin.cases with
  | zero => exact (div_le_div_of_nonneg_right (p.safe.widths.rad_le i.succ)
      (by norm_num : (0:ℝ) ≤ 4)).trans (main i le_rfl)
  | succ j => exact main j (Fin.succ_le_succ_iff.mp h)

/-- Attenuation and depth difference for a pair crossing two blocks.
The full selected-cell denominator uses retained entries and padded zeros. -/
theorem PreparedColumn.paid_pair (p : PreparedColumn a f R)
    (reg : Sweep.Regular (index a.u) a.M f)
    (bd : Cap (WindowLaw.rank a.row) a.M)
    (U : Fields a R) (x : Circles a) (i : Fin a.tail.length)
    (j : Index a) (hj : j < i.succ) (z : Arc.C)
    (later earlier : ℝ)
    (hl : |later - laterDepth a i| ≤ (fittedSource a f).width i.succ / 4)
    (he : |earlier - (fittedSource a f).depth j| ≤ (fittedSource a f).width j / 4) :
    let g := p.safe.widths.geom U
    weylLog z (exp (-(later-earlier))) + surplus z (laterDepth a i) a.M (laterBefore a i) ≤
      Sweep.deficit z (exp (-(later+earlier))) f (nodeSums f U (g.savedEntry x)) (standard a.M) := by
  have l := abs_le.mp (hl.trans (scale_tiny p i i.succ le_rfl))
  have e := abs_le.mp (he.trans (scale_tiny p i j hj.le))
  have r := separation_all a f i j hj
  have d := later_pos a i
  have l' := abs_le.mp (hl.trans (scale_quiet p i i.succ le_rfl))
  have e' := abs_le.mp (he.trans (scale_quiet p i j hj.le))
  have r' := separation_fine a f i j hj
  have key : (1-tol)*(later+earlier) ≤ later-earlier := by
    have x := mul_le_mul_of_nonneg_left l'.1 tol_pos.le
    have tl := mul_le_mul_of_nonneg_right tol_le (mul_pos tol_pos d).le
    have w : 0 ≤ tol * earlier + tol/8*(tol*laterDepth a i) := by
      have := mul_le_mul_of_nonneg_left e'.1 tol_pos.le
      linarith only [this,mul_nonneg tol_pos.le r.1]
    linarith only [x,e'.2,r',w,tl,mul_pos tol_pos d]
  exact physical_payment reg bd p U _ ((p.safe.widths.geom U).saved_bound x) i z
    (t:=later+earlier) (b:=later-earlier) (by linarith only [l,e,r,d])
    (by linarith only [l,e,r,d]) key (by linarith only [l,e,r,d])
    aligned_le_rank (fun k h => aligned_on_band k i h)

end Contour.Torus.Iterated.Fitted.Outside

