import Hopkins.Cost
import Hopkins.PhaseDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# First and second derivatives of the real phase on a parametrised arc

Using the logarithm of the squared norm avoids choosing a branch of the
complex logarithm. In particular no slit-plane hypothesis is needed.
-/
namespace Hopkins
open Filter Topology Complex

variable {c : ℝ → ℂ} {g : ℂ → ℂ} {q t : ℝ}

private theorem log_norm_curve (hc : DifferentiableAt ℝ c t) (hn : c t ≠ 0) :
    HasDerivAt (fun s => Real.log ‖c s‖) (deriv c t / c t).re t := by
  have hRe := reCLM.hasFDerivAt.comp_hasDerivAt t hc.hasDerivAt
  have hIm := imCLM.hasFDerivAt.comp_hasDerivAt t hc.hasDerivAt
  have hSq : HasDerivAt (fun s => normSq (c s)) _ t := (hRe.mul hRe).add (hIm.mul hIm)
  have hs : normSq (c t) ≠ 0 := by
    rw [normSq_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)
  have hd := (hSq.log hs).const_mul ((1:ℝ)/2)
  have he : (fun s => ((1:ℝ)/2) * Real.log (normSq (c s))) = (fun s => Real.log ‖c s‖) := by
    ext s
    rw [normSq_eq_norm_sq,Real.log_pow]
    push_cast
    ring
  rw [he] at hd
  apply hd.congr_deriv
  simp only [Function.comp_apply, reCLM_apply, imCLM_apply, Complex.div_re]
  ring

theorem cost_has_first (hg : AnalyticAt ℂ g (c t)) (hc : DifferentiableAt ℝ c t)
    (hn : c t ≠ 0) (q : ℝ) :
    HasDerivAt (fun s => cost g q (c s))
      ((deriv g (c t) - (q:ℂ) / c t) * deriv c t).re t := by
  have hd := hg.differentiableAt.hasDerivAt.scomp t hc.hasDerivAt
  have he := reCLM.hasFDerivAt.comp_hasDerivAt t hd
  have hl := (log_norm_curve hc hn).const_mul q
  apply (he.sub hl).congr_deriv
  rw [show (deriv g (c t) - (q:ℂ) / c t) * deriv c t =
      deriv c t * deriv g (c t) - (q:ℂ) * (deriv c t / c t) by ring]
  rw [Complex.sub_re,Complex.mul_re (q:ℂ),ofReal_re,ofReal_im,zero_mul,sub_zero]
  rfl

theorem cost_first_zero (hg : AnalyticAt ℂ g (c t)) (hc : DifferentiableAt ℝ c t)
    (hn : c t ≠ 0) (hcrit : c t * deriv g (c t) = (q : ℂ)) :
    deriv (fun s => cost g q (c s)) t = 0 := by
  have he : deriv g (c t) = (q:ℂ) / c t := (eq_div_iff hn).mpr ((mul_comm _ _).trans hcrit)
  rw [(cost_has_first hg hc hn q).deriv, he, sub_self, zero_mul, Complex.zero_re]

theorem cost_has_second (hg : AnalyticAt ℂ g (c t)) (hc : ContDiffAt ℝ 2 c t)
    (hn : c t ≠ 0) (q : ℝ) :
    HasDerivAt (deriv (fun s => cost g q (c s)))
      ((deriv (deriv g) (c t) * deriv c t + (q:ℂ) * deriv c t / (c t)^2) * deriv c t +
        (deriv g (c t) - (q:ℂ) / c t) * deriv (deriv c) t).re t := by
  have hc' := (hc.differentiableAt (by norm_num)).hasDerivAt
  have hdc : ContDiffAt ℝ 1 (deriv c) t :=
    (hc.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1:ℝ)))
  have hdc' := (hdc.differentiableAt le_rfl).hasDerivAt
  have h₁ := hg.deriv.differentiableAt.hasDerivAt.scomp t hc'
  have h₂ := (hasDerivAt_const t (q:ℂ)).div hc' hn
  have hd := reCLM.hasFDerivAt.comp_hasDerivAt t ((h₁.sub h₂).mul hdc')
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hc.eventually (by norm_num), hc.continuousAt.eventually hg.eventually_analyticAt,
      hc.continuousAt.eventually (eventually_ne_nhds hn)] with s hs hgs hns
    exact (cost_has_first hgs (hs.differentiableAt (by norm_num)) hns q).deriv
  · simp only [Function.comp_apply, reCLM_apply, smul_eq_mul]
    congr 1
    ring

theorem cost_second_eq (hg : AnalyticAt ℂ g (c t)) (hc : ContDiffAt ℝ 2 c t)
    (hn : c t ≠ 0) :
    deriv (deriv (fun s => cost g q (c s))) t =
      ((deriv (deriv g) (c t) * deriv c t + (q:ℂ) * deriv c t / (c t)^2) * deriv c t +
        (deriv g (c t) - (q:ℂ) / c t) * deriv (deriv c) t).re :=
  (cost_has_second hg hc hn q).deriv

end Hopkins
