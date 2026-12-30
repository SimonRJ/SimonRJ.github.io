import Contour.SpinApprox

/-!
# A logarithmic error criterion without a uniform relative cutoff

The witness on each active point may be any logarithm, with arbitrary
branch jumps. The principal logarithm of the residual ratio is a
measurable choice with no larger norm. The resulting correction can
be large wherever the coordinate envelopes allow it.
-/
noncomputable section
variable [Contour.Tilt.Setup]
open MeasureTheory Finset UnitAddTorus
namespace Contour.Torus.Iterated.Fitted.Spin
open OPAC038 OPAC038.Torus OPAC038.Torus.Iterated OPAC038.Torus.Iterated.Fitted
open Shift WindowLaw Stage.ClippedProduct Stage.Volume Clipped Character Reflection EqualBlock
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {r n : ℕ} {row ks : List ℕ} {f : ℕ → ℕ}

open PhaseSum

variable {a : Sample} {D : Angles a} {s : Fin (tail a) → ℝ} {B L t c : ℝ}
variable {p : Pieces a}

theorem principal_le (w : ℂ) : ‖Complex.log (Complex.exp w)‖ ≤ ‖w‖ := by
  by_cases h : |w.im| < Real.pi
  · rw [Complex.log_exp (abs_lt.mp h).1 (abs_lt.mp h).2.le]
  have m := (Complex.abs_arg_le_pi (Complex.exp w)).trans (le_of_not_gt h)
  have b := pow_le_pow_left₀ (abs_nonneg _) m 2
  rw [sq_abs,sq_abs] at b
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.log_re,Complex.norm_exp,
    Real.log_exp,Complex.log_im,← sq]
  exact add_le_add le_rfl b

/-- No measurability of the lift itself is required. -/
def HasLift (q : ℂ) (d : ℝ) :=
  ∃ w : ℂ, Complex.exp w = q ∧ 100001 * ‖w‖ ≤ d

theorem lift_iff (q : ℂ) (d : ℝ) :
    HasLift q d ↔ q ≠ 0 ∧ 100001 * ‖Complex.log q‖ ≤ d := by
  constructor
  · rintro ⟨w,rfl,h⟩
    exact ⟨Complex.exp_ne_zero _,(mul_le_mul_of_nonneg_left (principal_le w)
      (by norm_num : (0 : ℝ) ≤ 100001)).trans h⟩
  · rintro ⟨n,h⟩
    exact ⟨_,Complex.exp_log n,h⟩

theorem lifted_remainder {q w e : ℂ} {d : ℝ} (factor : q = Complex.exp w * (1+e))
    (small : ‖e‖ ≤ 1/2) (paid : 100001 * ‖w‖ + 150002 * ‖e‖ ≤ d) :
    HasLift q d := by
  have n : 1 + e ≠ 0 := by
    intro he
    rw [show e = -1 by linear_combination he,norm_neg,norm_one] at small
    norm_num at small
  refine ⟨w + Complex.log (1+e),?_,?_⟩
  · rw [factor,Complex.exp_add,Complex.exp_log n]
  · linarith only [norm_add_le w (Complex.log (1+e)),Complex.norm_log_one_add_half_le_self small,
      norm_nonneg e,paid]

structure LogEstimate (f : ℕ → ℕ) (D : Angles a) (B L t c : ℝ)
    (s : Fin (tail a) → ℝ) (p : Pieces a) : Prop where
  meas : ∀ i, Measurable (p i)
  measurable : Measurable (relError f D L t c s p)
  local_error : ∀ i x, ‖p i x‖ ≤ u a B * coordinateEnvelope (dim a) (first a) L i x
  lift : ∀ z, active D L t z → HasLift (1 + diff f D L t c s p z) (budget a B L z)

theorem LogEstimate.control (h : LogEstimate f D B L t c s p) (hb : 0 < B)
    (z : Product a) : 1 + relError f D L t c s p z ≠ 0 ∧
      100001 * ‖Complex.log (1 + relError f D L t c s p z)‖ ≤ budget a B L z := by
  by_cases hz : active D L t z
  · rw [relError,Set.indicator_of_mem (show z ∈ {z | active D L t z} from hz)]
    exact (lift_iff _ _).mp (h.lift z hz)
  · rw [relError,Set.indicator_of_not_mem (show z ∉ {z | active D L t z} from hz),
      add_zero,Complex.log_one,norm_zero,mul_zero]
    exact ⟨one_ne_zero,budget_nonneg a hb L z⟩

def LogEstimate.canonical (h : LogEstimate f D B L t c s p) (hb : 0 < B) (big : 10^6 ≤ L) :
    LocalLog a B L (traceRegion D t) where
  large := big
  slice := p
  Z := fun z => meanPart D L t p z + Complex.log (1 + relError f D L t c s p z)
  meas := h.meas
  measZ := (mean_measurable D L t h.meas).add (measurable_const.add h.measurable).clog
  local_error := h.local_error
  residual := by
    intro z
    change 100001 * ‖meanPart D L t p z + Complex.log (1 + relError f D L t c s p z)
      - meanPart D L t p z‖ ≤ budget a B L z
    rw [add_sub_cancel_left]
    exact (h.control hb z).2

theorem LogEstimate.factors (h : LogEstimate f D B L t c s p) (hb : 0 < B)
    (big : 10^6 ≤ L) (hc : 0 < c) (tie : Tied D s)
    (hf : Profile a.n f) (h1 : 1 ≤ f 1) :
    Factors f D t s c (byBlock a) (h.canonical hb big) := by
  apply (factors_iff tie hf h1 _).mpr
  intro y hy x hx hv
  let z := sourceAt a x y
  have ez : coords a (byBlock a) z = (x,y) := (coords a (byBlock a)).apply_symm_apply _
  have hz : active D L t z := by
    unfold active
    rw [ez]
    exact ⟨hy,hx,hv⟩
  have den : (c:ℂ) * Complex.exp (meanPart D L t p z) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hc.ne') (Complex.exp_ne_zero _)
  change _ = (c:ℂ) * Complex.exp (meanPart D L t p z +
    Complex.log (1 + relError f D L t c s p z))
  rw [Complex.exp_add,Complex.exp_log (h.control hb z).1,relError,
    Set.indicator_of_mem (show z ∈ {z | active D L t z} from hz),
    diff,ez,add_sub_cancel,← mul_assoc,mul_div_cancel₀ _ den]


open Tilt Tilt.Sweep Tilt.Growth

end Contour.Torus.Iterated.Fitted.Spin
