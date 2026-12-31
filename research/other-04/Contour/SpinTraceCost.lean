import Contour.CoupledTrace
import Contour.SpinMixed

/-!
# A common trace budget for the mixed power logarithm

The denominator is evaluated at the first family of laws. The second
family may change every block and may use a different displacement.
The same envelope controls all choices of intermediate blocks.
-/
noncomputable section
variable [Contour.Tilt.Setup]
open MeasureTheory Finset Real

namespace Contour.Torus.Iterated.Fitted.Spin
open OPAC038 OPAC038.Torus OPAC038.Torus.Iterated OPAC038.Torus.Iterated.Fitted
variable {ι : Type} [Fintype ι] {w w' : ι → ℂ} {cost : ι → ℝ}

end Contour.Torus.Iterated.Fitted.Spin

namespace Contour.Coupled.FiniteSource
open OPAC038 OPAC038.Coupled
open Contour.Torus.Iterated.Fitted.Spin
variable {ι κ : Type} [Fintype ι] [LinearOrder ι] {R : ℝ}
variable (s : FiniteSource ι κ)

omit [LinearOrder ι] in
theorem trace_top_tenth (hr : 0 ≤ R) (p : κ) (hd : s.depth s.top = 0)
    (hp : 0 < s.size s.top)
    (width : (s.frequency p : ℝ) * s.amplitude R s.top ≤ 1/100) :
    s.traceCost R p s.top ≤ 1/10 := by
  rw [real_traceCost]
  let x := (s.frequency p : ℝ) * s.amplitude R s.top
  have hx : 0 ≤ x := mul_nonneg (Nat.cast_nonneg _) (s.amplitude_nonneg hr s.top)
  have hpos : (0:ℝ) < s.aligned p :=
    lt_of_lt_of_le (by exact_mod_cast hp) (s.aligned_top p hd)
  have ratio : s.realWeight p s.top / s.aligned p ≤ 1 :=
    (div_le_one hpos).mpr (s.aligned_single p s.top)
  have b : 0 ≤ 3 * (Real.exp x - 1) :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.one_le_exp hx))
  apply (mul_le_mul_of_nonneg_right ratio b).trans
  rw [one_mul]
  change x ≤ 1/100 at width
  have t := Real.exp_bound_div_one_sub_of_interval hx (by linarith only [width])
  have r : (1:ℝ)/(1-x) ≤ 31/30 := by
    rw [div_le_iff₀ (by linarith only [width] : 0 < 1-x)]
    linarith only [width]
  linarith only [t,r]

structure TightHierarchy (R : ℝ) : Prop where
  nonneg : 0 ≤ R
  topZero : s.depth s.top = 0
  topPos : 0 < s.size s.top
  topWidth : ∀ p, (s.frequency p : ℝ) * s.amplitude R s.top ≤ 1/100
  before : ∀ j, j ≠ s.top → 0 < s.previous j
  depth : ∀ j, j ≠ s.top → 0 < s.depth j
  separated : ∀ j, j ≠ s.top → ∀ g, g < j → s.depth g ≤ s.depth j/2
  widths : ∀ j, j ≠ s.top → s.amplitude R j ≤ s.depth j/4
  budget : ∑ j ∈ Finset.univ.erase s.top, s.allowed R j ≤ 1/10

variable {s}

theorem TightHierarchy.hierarchy (h : s.TightHierarchy R) : s.Hierarchy R :=
  ⟨h.nonneg,h.topZero,h.topPos, fun p => (h.topWidth p).trans (by norm_num),
    h.before,h.depth,h.separated,h.widths,h.budget.trans (by norm_num)⟩

theorem TightHierarchy.trace (h : s.TightHierarchy R) (p : κ) :
    ∑ j, s.traceCost R p j ≤ 1/5 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s.top)]
  have a := s.trace_top_tenth h.nonneg p h.topZero h.topPos (h.topWidth p)
  have b : ∑ j ∈ Finset.univ.erase s.top, s.traceCost R p j ≤ 1/10 := by
    refine (Finset.sum_le_sum ?_).trans h.budget
    intro j hj
    have ne := (Finset.mem_erase.mp hj).1
    exact s.trace_later h.nonneg p j (h.before j ne) (h.depth j ne) (h.separated j ne) (h.widths j ne)
  linarith only [a,b]

variable (s) (μ ν : ι → Measure ℂ)
  [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]

variable {s μ ν} {u v : ι → Disk R}

end Contour.Coupled.FiniteSource
