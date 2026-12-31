import Hopkins.Contour
import Hopkins.LaurentIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Exact integration over a product of winding-one curves

Take the logarithmic measure c′(t) / (2πi c(t)) along each curve.
A continuous lift of the angle suffices, since its associated complex
logarithm is differentiable in the interior by local comparison with
the principal branch. The logarithmic measure annihilates all nonconstant
Laurent monomials by direct integration of their primitives. The Jacobian
is allowed to vanish, and the argument need not be monotone.
-/
noncomputable section
namespace Hopkins
open MeasureTheory Set Topology Filter OPAC038 OPAC038.FrobeniusPoly

def twoPiI : ℂ := 2 * Real.pi * Complex.I

theorem twoPiI_ne : twoPiI ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
    Complex.I_ne_zero

def logJac (c : ℝ → ℂ) (t : ℝ) : ℂ :=
  derivWithin c (Icc 0 1) t / c t / twoPiI

variable {c : ℝ → ℂ}

theorem OneTurn.ne_zero (hw : OneTurn c) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : c t ≠ 0 :=
  norm_pos_iff.mp (hw.disk t ht).1

theorem OneTurn.lift_log (hw : OneTurn c) :
    ∃ G : ℝ → ℂ, ContinuousOn G (Icc 0 1) ∧ G 1 - G 0 = twoPiI ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (G t) = c t := by
  obtain ⟨θ,hθ,h0,h1,he⟩ := hw.lift
  let G (t : ℝ) := (Real.log ‖c t‖ : ℂ) + θ t * Complex.I
  refine ⟨G,?_,?_,?_⟩
  · have hc := hw.cont.norm.log (fun t ht => (hw.disk t ht).1.ne')
    exact (Complex.continuous_ofReal.comp_continuousOn hc).add
      ((Complex.continuous_ofReal.comp_continuousOn hθ).mul continuousOn_const)
  · simp [G,h0,h1,hw.loop,twoPiI]
  · intro t ht
    rw [show G t = _ from rfl,Complex.exp_add, ← Complex.ofReal_exp,
      Real.exp_log (hw.disk t ht).1]
    exact (he t ht).symm

/-- A continuous lifted logarithm has the expected derivative, irrespective
of branch cuts elsewhere on the loop. -/
theorem OneTurn.log_derivative (hw : OneTurn c) (hs : ContDiffOn ℝ 1 c (Icc 0 1))
    {G : ℝ → ℂ} (hc : ContinuousOn G (Icc 0 1))
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (G t) = c t) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt G (derivWithin c (Icc 0 1) t / c t) t := by
  have htn := Icc_mem_nhds ht.1 ht.2
  have ht' : t ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self ht
  have hd := ((hs.differentiableOn le_rfl t ht').hasDerivWithinAt.hasDerivAt htn).div_const (c t)
  have hne := hw.ne_zero ht'
  have hlog := hd.clog_real (by rw [div_self hne]; exact Complex.one_mem_slitPlane)
  rw [div_self hne,div_one] at hlog
  apply (hlog.add_const (G t)).congr_of_eventuallyEq
  have hv : ContinuousAt (fun s => (G s - G t).im) t :=
    Complex.continuous_im.continuousAt.comp ((hc.continuousAt htn).sub continuousAt_const)
  have hsmall : ∀ᶠ y in 𝓝 t, (G y - G t).im ∈ Ioo (-Real.pi) Real.pi :=
    hv.tendsto.eventually (Ioo_mem_nhds (by simp [Real.pi_pos]) (by simp [Real.pi_pos]))
  filter_upwards [htn,hsmall] with s hst hb
  rw [← hg s hst,← hg t ht',← Complex.exp_sub,Complex.log_exp hb.1 hb.2.le,
    sub_add_cancel]

theorem OneTurn.jac_cont (hw : OneTurn c) (hs : ContDiffOn ℝ 1 c (Icc 0 1)) :
    ContinuousOn (logJac c) (Icc 0 1) := by
  have hd := hs.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  exact (hd.div hw.cont (fun _ ht => hw.ne_zero ht)).div continuousOn_const (fun _ _ => twoPiI_ne)

theorem OneTurn.jac_moment (hw : OneTurn c) (hs : ContDiffOn ℝ 1 c (Icc 0 1)) (k : ℤ) :
    (∫ t in (0:ℝ)..1, logJac c t * c t ^ k) = if k = 0 then 1 else 0 := by
  have hi := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) zero_le_one
    ((hw.jac_cont hs).mul (hw.cont.zpow₀ k (fun _ ht => Or.inl (hw.ne_zero ht))))
  by_cases hk : k = 0
  · subst k
    obtain ⟨G,hc,hG,hg⟩ := hw.lift_log
    have hd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
        HasDerivAt (fun s => G s / twoPiI) (logJac c t * c t ^ (0:ℤ)) t := by
      rw [zpow_zero,mul_one]
      exact (hw.log_derivative hs hc hg ht).div_const _
    rw [if_pos rfl, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (hc.div continuousOn_const (fun _ _ => twoPiI_ne)) hd hi]
    simp only [Pi.div_apply,← sub_div,hG,div_self twoPiI_ne]
  have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk
  have hp := hw.cont.zpow₀ k (fun _ ht => Or.inl (hw.ne_zero ht))
  have hd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (fun s => c s ^ k / (k:ℂ) / twoPiI) (logJac c t * c t ^ k) t := by
    have ht' : t ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self ht
    have hne := hw.ne_zero ht'
    have h := (hs.differentiableOn le_rfl t ht').hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
    have hb := (((hasDerivAt_zpow k (c t) (Or.inl hne)).comp t h).div_const
      (k:ℂ)).div_const twoPiI
    apply hb.congr_deriv
    rw [logJac,zpow_sub₀ hne,zpow_one]
    field_simp [hk', hne, twoPiI_ne]
    ring
  rw [if_neg hk, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    ((hp.div continuousOn_const (fun _ _ => hk')).div continuousOn_const (fun _ _ => twoPiI_ne))
    hd hi]
  simp [hw.loop]


/-- The logarithmic derivative is nonsingular on the closed interval.
The extension off the interval only supplies a globally defined unit. -/
def contourUnit (c : ℝ → ℂ) (t : ℝ) : ℂˣ :=
  if h : c t = 0 then 1 else Units.mk0 _ h

theorem OneTurn.unit_eq (hw : OneTurn c) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (contourUnit c t : ℂ) = c t := by simp [contourUnit,hw.ne_zero ht]

def unitInterval : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)

instance : IsProbabilityMeasure unitInterval := by
  constructor
  rw [unitInterval,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc]
  simp

theorem OneTurn.coordinate_moment (hw : OneTurn c) (hs : ContDiffOn ℝ 1 c (Icc 0 1))
    (k : ℤ) :
    Integrable (fun t => logJac c t * (contourUnit c t : ℂ) ^ k) unitInterval ∧
    (∫ t, logJac c t * (contourUnit c t : ℂ) ^ k ∂unitInterval) =
       if k = 0 then 1 else 0 := by
  have he : (fun t => logJac c t * (contourUnit c t : ℂ) ^ k) =ᵐ[unitInterval]
      (fun t => logJac c t * c t ^ k) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))]
      with t ht
    rw [hw.unit_eq (Ioc_subset_Icc_self ht)]
  have hc := (hw.jac_cont hs).mul (hw.cont.zpow₀ k (fun _ ht => Or.inl (hw.ne_zero ht)))
  have hi : Integrable (fun t => logJac c t * c t ^ k) unitInterval :=
    hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  refine ⟨hi.congr he.symm, ?_⟩
  rw [integral_congr_ae he,unitInterval, ← intervalIntegral.integral_of_le zero_le_one,
    hw.jac_moment hs]

def cubeMeasure (r : ℕ) : Measure (Fin (r+1) → ℝ) := Measure.pi (fun _ => unitInterval)

instance (r : ℕ) : IsProbabilityMeasure (cubeMeasure r) := by
  unfold cubeMeasure
  infer_instance

variable {r : ℕ}

/-- The product rule uses the specified interval probability, not
unrestricted Lebesgue measure. -/
theorem interval_product (f : Fin (r+1) → ℝ → ℂ) (h : ∀ i, Integrable (f i) unitInterval) :
    Integrable (fun x => ∏ i, f i (x i)) (cubeMeasure r) ∧
    (∫ x, ∏ i, f i (x i) ∂cubeMeasure r) = ∏ i, ∫ t, f i t ∂unitInterval := by
  letI : MeasureSpace ℝ := ⟨unitInterval⟩
  letI : SigmaFinite (volume : Measure ℝ) := inferInstanceAs (SigmaFinite unitInterval)
  exact ⟨Integrable.fintype_prod (f := f) h,
    integral_fintype_prod_eq_prod (E := fun _ => ℝ) (Fin (r+1)) f⟩

def contourNodes (C : Fin (r+1) → ℝ → ℂ) (x : Fin (r+1) → ℝ) (i : Fin (r+1)) : ℂˣ :=
  contourUnit (C i) (x i)

def contourJacobian (C : Fin (r+1) → ℝ → ℂ) (x : Fin (r+1) → ℝ) : ℂ :=
  ∏ i, logJac (C i) (x i)

theorem contour_moments {C : Fin (r+1) → ℝ → ℂ} (hw : ∀ i, OneTurn (C i))
    (hs : ∀ i, ContDiffOn ℝ 1 (C i) (Icc 0 1)) :
    MonomialMoments (cubeMeasure r) (contourNodes C) (contourJacobian C) := by
  have h (u : E r) := interval_product
    (fun i t => logJac (C i) t * (contourUnit (C i) t : ℂ) ^ u i)
    (fun i => ((hw i).coordinate_moment (hs i) (u i)).1)
  constructor
  · intro u
    simp only [contourJacobian, laurentMon, contourNodes, ← Finset.prod_mul_distrib]
    exact (h u).1
  intro u
  simp only [contourJacobian,laurentMon,contourNodes,← Finset.prod_mul_distrib]
  rw [(h u).2]
  have e (i : Fin (r+1)) := ((hw i).coordinate_moment (hs i) (u i)).2
  simp only [e]
  by_cases he : u = 0
  · simp [he]
  · rw [if_neg he]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem character_contours (row : List ℕ) (n : ℕ) (hn : 0 < n) (f : ℕ → ℕ)
    {C : Fin (row.length-1+1) → ℝ → ℂ} (hw : ∀ i, OneTurn (C i))
    (hs : ∀ i, ContDiffOn ℝ 1 (C i) (Icc 0 1)) :
    (∫ x, contourJacobian C x * rowIntegrand row n f (contourNodes C x)
      ∂cubeMeasure (row.length-1)) = (Character.value n row f : ℂ) :=
  character_integral row n hn f (contour_moments hw hs)

end Hopkins
