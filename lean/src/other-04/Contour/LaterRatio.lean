import Contour.LaterWidth
import WidthIntegral

/-! Uniform later-block estimates for the fitted sample and actual
moment integral. The nearest odd choice and the ordinary ceilings
both have additive error at most one. -/

noncomputable section
variable [Contour.Tilt.Setup]
open Real
namespace Contour.Torus.Iterated.Fitted.Outside
open OPAC038 OPAC038.Torus OPAC038.Torus.Iterated OPAC038.Torus.Iterated.Fitted OPAC038.Torus.Iterated.Fitted.Outside
open Shift Spin Tilt Tilt.Sweep Tilt.Growth WindowLaw

theorem laterSigma_sharp (a : Sample) (i : Fin a.tail.length) :
    0 < laterSigma a widthJ i ∧ laterSigma a widthJ i ^ 2 ≤ 4/slk * step a.M := by
  have bd := Bands.sharp_rank a
  have big := big_M a.S
  have mp : 0 < (rt a.M) := rt_pos (by omega)
  obtain ⟨_,_,hi,lo,_⟩ := laterSigma_fine a i widthJ widthJ_bounds bd
  refine ⟨lt_of_lt_of_le (by positivity) lo,hi.trans ?_⟩
  obtain ⟨ha,hb,hs⟩ := laterRank a i
  have cp : ((laterBefore a i:ℝ)+(laterDim a i:ℝ))^2 ≤ 25/32*(rt a.M) :=
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hs) 2).trans bd.real
  have hp : 0 < (laterBefore a i:ℝ) := by exact_mod_cast ha
  have hb' : 0 < (laterDim a i:ℝ) := by exact_mod_cast hb
  have ap : 0 < (laterBefore a i:ℝ) + laterDim a i := by positivity
  have w : (laterBefore a i:ℝ)*((laterBefore a i:ℝ)+laterDim a i) ≤ rt a.M := by
    nlinarith only [cp,mp,mul_nonneg hb'.le ap.le]
  have rat := (div_le_iff₀ hp).mp (laterRatio_bounds a i).2
  have sp := slk_pos
  have st := (step_small (Saddle.initial a.h) a.S).1
  have k : (laterDim a i:ℝ)*((laterBefore a i:ℝ)+laterDim a i) ≤ 2*step a.M*rt a.M := by
    linarith only [mul_le_mul_of_nonneg_right rat ap.le,mul_le_mul_of_nonneg_left w st.le]
  rw [div_le_iff₀ mp]
  have g := mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ 2/slk)
  exact le_trans (le_of_eq (by ring)) (g.trans_eq (by ring))

theorem laterSigma_step (a : Sample) (i : Fin a.tail.length) :
    0 < laterSigma a widthJ i ∧ laterSigma a widthJ i ^ 2 ≤ lam * step a.M := by
  obtain ⟨p,h⟩ := laterSigma_sharp a i
  have st := (step_small (Saddle.initial a.h) a.S).1
  refine ⟨p,h.trans (mul_le_mul_of_nonneg_right (le_trans ?_ lam_slk) st.le)⟩
  exact div_le_div_of_nonneg_right (by norm_num) slk_pos.le

theorem laterSigma_tiny (a : Sample) (i : Fin a.tail.length) :
    laterSigma a widthJ i ^ 2 ≤ 1/5000 := by
  refine (laterSigma_sharp a i).2.trans ?_
  have h := (step_fine (Saddle.initial a.h) a.S).2.trans thin_slk
  have sp := slk_pos
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4/slk)).trans ?_
  rw [show 4/slk*(slk/10^6) = 4/10^6 by field_simp]
  norm_num

theorem laterSigma_small {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M →
      ∀ i : Fin a.tail.length, laterSigma a widthJ i < ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (exp ((lam/ε^2)^3))
  refine ⟨m,?_⟩
  intro a am i
  have sp := lam_pos
  have hm' := Real.log_lt_log (Real.exp_pos _) (hm.trans_le (rt_le am))
  rw [Real.log_exp] at hm'
  obtain ⟨hc,heq,hw⟩ := Saddle.cube_facts (Saddle.large a.h a.S)
  have low : lam/ε^2 < Saddle.cube a.M := by
    by_contra! h
    have b := (pow_le_pow_left₀ (by linarith : 0 ≤ Saddle.cube a.M) h 3)
    rw [heq] at b
    exact (not_lt_of_ge b) hm'
  have v := (div_lt_iff₀ (by positivity)).mp low
  have b := mul_lt_mul_of_pos_right v (step_small (Saddle.initial a.h) a.S).1
  have q := (laterSigma_step a i).2
  by_contra! hn
  linarith only [q,pow_le_pow_left₀ he.le hn 2,b,congrArg (fun x => x*ε^2) hw]

end Contour.Torus.Iterated.Fitted.Outside

