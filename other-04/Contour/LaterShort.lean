import Contour.LaterRatio

/-!
# Later widths at the rank-dependent scale

The scale hypothesis for the trace hierarchy concerns the width
relative to the previous block total divided by the full rank.
Absolute uniform smallness of sigma alone would lose this ratio.
-/
noncomputable section
variable [Contour.Tilt.Setup]
open Real
namespace Contour.Torus.Iterated.Fitted.Outside
open OPAC038 OPAC038.Torus OPAC038.Torus.Iterated OPAC038.Torus.Iterated.Fitted OPAC038.Torus.Iterated.Fitted.Outside
open Shift Spin Tilt Tilt.Sweep Tilt.Growth WindowLaw

/-- The rank factor squared can be absorbed by the denominator M. -/
theorem laterSigma_rank (a : Sample) (i : Fin a.tail.length)
    (bd : Cap (WindowLaw.rank a.row) a.M) :
    (laterSigma a widthJ i)^2 * (rank a.row:ℝ)^2 ≤
      lam * step a.M * (laterBefore a i:ℝ)^2 := by
  have big := big_M a.S
  have mp : 0 < (rt a.M) := rt_pos (by omega)
  have cap : (rank a.row:ℝ)^2 ≤ rt a.M := by
    have := rt_nonneg a.M
    linarith only [bd.real,this]
  obtain ⟨_,_,hi,_,_⟩ := laterSigma_bounds a i widthJ widthJ_bounds bd
  obtain ⟨ha,hb,_⟩ := laterRank a i
  have ap : 0 < (laterBefore a i:ℝ) := by exact_mod_cast ha
  have bp : 0 < (laterDim a i:ℝ) := by exact_mod_cast hb
  have rat := (div_le_iff₀ ap).mp (laterRatio_bounds a i).2
  obtain ⟨p,v⟩ := step_small (Saddle.initial a.h) a.S
  have b : (laterBefore a i:ℝ) + laterDim a i ≤ 2 * laterBefore a i := by
    linarith only [ap,rat,mul_le_mul_of_nonneg_right v ap.le]
  refine (mul_le_mul_of_nonneg_left cap (sq_nonneg _)).trans ?_
  refine ((le_div_iff₀ mp).mp hi).trans ?_
  have k : (laterDim a i:ℝ)*((laterBefore a i:ℝ)+laterDim a i) ≤ 4*step a.M*(laterBefore a i:ℝ)^2 := by
    linarith only [mul_le_mul_of_nonneg_right rat (show 0 ≤ 2*(laterBefore a i:ℝ) by positivity),
      mul_le_mul_of_nonneg_left b bp.le]
  have lp := lam_pos
  have g := mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ lam/100)
  have pq : 0 ≤ lam*step a.M*(laterBefore a i:ℝ)^2 := by positivity
  linarith only [g,pq]

/-- A threshold independent of the sample's block count or rank. -/
theorem later_step_small (C : ℝ) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → C * step a.M ≤ 1 := by
  obtain ⟨m,hm⟩ := exists_nat_gt (exp (C^3))
  refine ⟨m,?_⟩
  intro a am
  have hm' := Real.log_lt_log (Real.exp_pos _) (hm.trans_le (rt_le am))
  rw [Real.log_exp] at hm'
  obtain ⟨hc,heq,hw⟩ := Saddle.cube_facts (Saddle.large a.h a.S)
  have low : C ≤ Saddle.cube a.M := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by linarith only [hc])
    rw [heq]; exact hm'.le
  have v := mul_le_mul_of_nonneg_right low (step_small (Saddle.initial a.h) a.S).1.le
  rwa [mul_comm (Saddle.cube a.M),hw] at v

theorem later_short {R : ℝ} (_hR : 1 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → Cap (WindowLaw.rank a.row) a.M →
      ∀ i : Fin a.tail.length, |laterDepth a i * laterSigma a widthJ i| * (R+1) ≤
        laterDepth a i * laterBefore a i / (48*(WindowLaw.rank a.row:ℝ)) := by
  obtain ⟨m,hm⟩ := later_step_small (lam*(48*(R+1))^2)
  refine ⟨m,?_⟩
  intro a am bd i
  have rankp : 0 < (rank a.row:ℝ) := by exact_mod_cast a.rank_pos
  have d := (laterDepth_bounds a i).1
  have s := (laterSigma_step a i).1
  have q : laterSigma a widthJ i * (R+1) * (48*(rank a.row:ℝ)) ≤ (laterBefore a i:ℝ) := by
    apply le_of_sq_le_sq _ (Nat.cast_nonneg _)
    have h := mul_le_mul_of_nonneg_right (laterSigma_rank a i bd) (sq_nonneg (48*(R+1)))
    have u := mul_le_mul_of_nonneg_right (hm a am) (sq_nonneg (laterBefore a i:ℝ))
    linarith only [h,u]
  rw [abs_of_nonneg (mul_nonneg d s.le),le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left q d]

end Contour.Torus.Iterated.Fitted.Outside

