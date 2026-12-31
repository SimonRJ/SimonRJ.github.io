import Hopkins.TailSchurColumn
import Hopkins.GaussianPair
import Hopkins.MoveDeriv
import Hopkins.ContourIntegral
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# First-order limits for the actual deformed contours

The local variable is scaled by the speed of the logarithmic coordinate
at the limiting saddle. No speed of convergence of the moving critical
point is required. Subtracting the moving image of the centre before
taking the derivative removes the translation exactly.
-/
noncomputable section
namespace Hopkins
open Filter Topology
open scoped ComplexConjugate

variable {s : ℕ → ℝ} {c : ℝ → ℂ} {t : ℝ} {z : ℂ} {w : ℕ → ℂ}

def localParameter (c : ℝ → ℂ) (t s x : ℝ) : ℝ :=
  t + (x / ‖rawTangent c t‖) / s

def localNode (c : ℝ → ℂ) (t : ℝ) (z w : ℂ) (s x : ℝ) : ℂˣ :=
  contourUnit (movePoint z w ∘ c) (localParameter c t s x)

theorem localParameter_tendsto (hs : Tendsto s atTop atTop) (c : ℝ → ℂ) (t x : ℝ) :
    Tendsto (fun n => localParameter c t (s n) x) atTop (𝓝 t) := by
  simpa only [localParameter,add_zero] using
    (hs.const_div_atTop (x / ‖rawTangent c t‖)).const_add t

theorem scaled_curve_limit (hs : Tendsto s atTop atTop)
    (hc : DifferentiableAt ℝ c t) (x : ℝ) :
    Tendsto (fun n => (s n:ℂ) * (c (t + x / s n) - c t)) atTop
      (𝓝 (deriv c t * (x:ℂ))) := by
  by_cases hx : x = 0
  · simp [hx]
  have hd : Tendsto (fun n => x / s n) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hs.const_div_atTop x,?_⟩
    filter_upwards [hs.eventually (eventually_gt_atTop 0)] with n hn
    exact div_ne_zero hx hn.ne'
  apply ((hc.hasDerivAt.tendsto_slope_zero.comp hd).mul_const (x:ℂ)).congr'
  filter_upwards [hs.eventually (eventually_gt_atTop 0)] with n hn
  simp only [Function.comp_apply,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_div]
  field_simp [Complex.ofReal_ne_zero.mpr hx]

theorem localNode_eq (hz : 0 < z.im) (hw : Tendsto w atTop (𝓝 z))
    (hs : Tendsto s atTop atTop) (hc : DifferentiableAt ℝ c t) (hn : c t ≠ 0) (x : ℝ) :
    ∀ᶠ n in atTop, (localNode c t z (w n) (s n) x:ℂ) =
      movePoint z (w n) (c (localParameter c t (s n) x)) := by
  have h := tendsto_movePoint hz hw (hc.continuousAt.tendsto.comp
    (localParameter_tendsto hs c t x))
  filter_upwards [h.eventually_ne hn] with n h'
  simp only [Function.comp_apply] at h'
  simp [localNode,contourUnit,h']

theorem localNode_tendsto (hz : 0 < z.im) (hw : Tendsto w atTop (𝓝 z))
    (hs : Tendsto s atTop atTop) (hc : DifferentiableAt ℝ c t) (hn : c t ≠ 0) (x : ℝ) :
    Tendsto (fun n => (localNode c t z (w n) (s n) x:ℂ)) atTop (𝓝 (c t)) := by
  apply (tendsto_movePoint hz hw (hc.continuousAt.tendsto.comp
    (localParameter_tendsto hs c t x))).congr'
  exact (localNode_eq hz hw hs hc hn x).mono fun _ h => h.symm

theorem localNode_scaled (hz : 0 < z.im) (hw : Tendsto w atTop (𝓝 z))
    (hs : Tendsto s atTop atTop) (hc : DifferentiableAt ℝ c t) (hn : c t ≠ 0) (x : ℝ) :
    Tendsto (fun n => (s n:ℂ) *
      ((localNode c t z (w n) (s n) x:ℂ) - movePoint z (w n) (c t))) atTop
      (𝓝 (Complex.I * c t * unitTangent c t * (x:ℂ))) := by
  have ha : Tendsto (fun i => (( (w i).im / z.im : ℝ) : ℂ)) atTop (𝓝 1) := by
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((Complex.continuous_im.continuousAt.tendsto.comp hw).div_const z.im)
    simpa only [Function.comp_def,div_self hz.ne',Complex.ofReal_one] using h
  have h := ha.mul (scaled_curve_limit hs hc (x / ‖rawTangent c t‖))
  have he : 1 * (deriv c t * ((x / ‖rawTangent c t‖:ℝ):ℂ)) =
      Complex.I * c t * unitTangent c t * (x:ℂ) := by
    rw [one_mul,Complex.ofReal_div,unitTangent,← mul_div_assoc (Complex.I*c t),rawTangent,
      mul_div_cancel₀ _ (mul_ne_zero Complex.I_ne_zero hn)]
    ring
  rw [he] at h
  apply h.congr'
  filter_upwards [localNode_eq hz hw hs hc hn x] with n hend
  rw [hend,movePoint,movePoint,localParameter,add_sub_add_right_eq_sub,← mul_sub,mul_left_comm]

theorem localNode_differences (hz : 0 < z.im) (hw : Tendsto w atTop (𝓝 z))
    (hs : Tendsto s atTop atTop) (hc : DifferentiableAt ℝ c t) (hn : c t ≠ 0)
    {d : ℕ} (x : Fin d → ℝ) :
    scaledLocalDiff atTop (fun n => (s n:ℂ)) (fun n i => localNode c t z (w n) (s n) (x i))
      (c t) (unitTangent c t) x := by
  intro i j
  have h := (localNode_scaled hz hw hs hc hn (x i)).sub (localNode_scaled hz hw hs hc hn (x j))
  simpa only [← mul_sub,sub_sub_sub_cancel_right,Complex.ofReal_sub] using h

theorem localNode_jacobian (hz : 0 < z.im) (hw : Tendsto w atTop (𝓝 z))
    (hs : Tendsto s atTop atTop) (hc : ContDiffAt ℝ 2 c t) (hn : c t ≠ 0)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) (x : ℝ) :
    Tendsto (fun n => logJac (movePoint z (w n) ∘ c) (localParameter c t (s n) x) /
      (‖rawTangent c t‖:ℂ)) atTop (𝓝 (unitTangent c t / (2*Real.pi))) := by
  have hh := movePoint_c2 hz hw hc
  have hp := localParameter_tendsto hs c t x
  have hp' := tendsto_id.prodMk hp
  have h := (((hh.2.2.1.comp hp').div (hh.2.1.comp hp') hn).div_const twoPiI).div_const
    (‖rawTangent c t‖:ℂ)
  have he : deriv c t / c t / twoPiI / (‖rawTangent c t‖:ℂ) =
      unitTangent c t / (2 * Real.pi) := by
    simp only [twoPiI,unitTangent,rawTangent,div_eq_mul_inv,mul_inv]
    ring
  rw [he] at h
  apply h.congr'
  filter_upwards [hp.eventually (isOpen_Ioo.mem_nhds ht)] with n hn'
  rw [logJac,derivWithin_of_mem_nhds (Icc_mem_nhds hn'.1 hn'.2)]
  rfl

end Hopkins
