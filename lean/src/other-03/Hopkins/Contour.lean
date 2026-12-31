import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Hopkins.ReductionEnd
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Explicit contour conditions for the open analytic work

We use a positive winding-one loop with a specified continuous lift of
its argument, with the parameter starting on the positive ray. This
convention allows a direct proof of the ray estimate in the height lemma.
A smooth parametrization can have zero speed away from the two peaks.
-/
noncomputable section
namespace Hopkins
open Filter Topology Set
open scoped ComplexConjugate

def direction (a : ℝ) : ℂ := Complex.exp ((a : ℂ) * Complex.I)

theorem direction_norm (a : ℝ) : ‖direction a‖ = 1 := Complex.norm_exp_ofReal_mul_I a

structure OneTurn (c : ℝ → ℂ) : Prop where
  loop : c 1 = c 0
  cont : ContinuousOn c (Icc 0 1)
  disk : ∀ t ∈ Icc (0 : ℝ) 1, ‖c t‖ ∈ Ioo (0 : ℝ) 1
  lift : ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc 0 1) ∧ θ 0 = 0 ∧ θ 1 = 2 * Real.pi ∧
    ∀ t ∈ Icc (0 : ℝ) 1, c t = (‖c t‖ : ℂ) * direction (θ t)

theorem OneTurn.ray {c : ℝ → ℂ} (h : OneTurn c) {a : ℝ} (ha : a ∈ Icc 0 (2 * Real.pi)) :
    ∃ t ∈ Icc (0 : ℝ) 1, ∃ r ∈ Ioc (0 : ℝ) 1, c t = (r : ℂ) * direction a := by
  obtain ⟨θ,hc,h0,h1,he⟩ := h.lift
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc zero_le_one hc
    (show a ∈ Icc (θ 0) (θ 1) by rwa [h0,h1])
  exact ⟨t,ht,‖c t‖,⟨(h.disk t ht).1,(h.disk t ht).2.le⟩,by rw [← ht', ← he t ht]⟩

/-- Real part of the analytic phase including the radial penalty. -/
def cost (g : ℂ → ℂ) (q : ℝ) (z : ℂ) := (g z).re - q * Real.log ‖z‖

def PeakAt (c : ℝ → ℂ) (g : ℂ → ℂ) (q t : ℝ) : Prop :=
  ContDiffAt ℝ 2 c t ∧ deriv c t ≠ 0 ∧
    c t * deriv g (c t) = (q : ℂ) ∧
    deriv (deriv (fun s => cost g q (c s))) t < 0

/-- A concrete sufficient path condition for a conjugate saddle pair.
All conditions are imposed on the same curve and at the same ratio. -/
def PeakPair (g : ℂ → ℂ) (q u : ℝ) : Prop :=
  DifferentiableOn ℂ g (Metric.ball 0 1) ∧
  (∀ z ∈ Metric.ball (0 : ℂ) 1, g (conj z) = conj (g z)) ∧
  ∃ c : ℝ → ℂ, OneTurn c ∧ ContDiffOn ℝ 1 c (Icc 0 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, c (1-t) = conj (c t)) ∧
    ∃ t ∈ Ioo (0 : ℝ) 1, 0 < (c t).im ∧ u = (c t).re / ‖c t‖ ∧
      PeakAt c g q t ∧ PeakAt c g q (1-t) ∧
      cost g q (c (1-t)) = cost g q (c t) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, s ≠ t → s ≠ 1-t → cost g q (c s) < cost g q (c t)

/-- At an unperturbed integer ratio it is enough to bound the height
on a winding loop by the height at the selected critical point. -/
theorem height_on_ray {g : ℂ → ℂ} {H : ℂ → ℝ} {q : ℕ} {z : ℂ}
    {a : ℝ} (ha : a ∈ Icc 0 (2 * Real.pi))
    (hH : ∀ w, ‖w‖ < 1 → H w = (g w).re) (hz : ‖z‖ < 1)
    (h : ∃ c : ℝ → ℂ, OneTurn c ∧
      ∀ t ∈ Icc (0 : ℝ) 1, cost g q (c t) ≤ cost g q z) :
    ∃ r ∈ Ioc (0 : ℝ) 1,
      saddleHeight H q ((r : ℂ) * direction a) ≤ saddleHeight H q z := by
  obtain ⟨c,hc,hmax⟩ := h
  obtain ⟨t,ht,r,hr,he⟩ := hc.ray ha
  refine ⟨r,hr,?_⟩
  rw [← he,saddleHeight,saddleHeight,hH _ (hc.disk t ht).2,hH z hz]
  exact hmax t ht

end Hopkins
