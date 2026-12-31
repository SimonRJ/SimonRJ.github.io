import Hopkins.Contour
import Hopkins.PhaseLimit
import Hopkins.Outer

/-!
# The remaining random contour statement, tied to the actual series

The following definitions fix the two series, the two rational ratios,
the angular convention, the critical equation, and the contour test.
The existence assertion for this data is an OPEN PROOF OBLIGATION.
-/
noncomputable section
namespace Hopkins
open Filter Topology Set MeasureTheory

def PairAt (x : ℕ → ℝ) (q j : ℕ) (u v : ℝ) : Prop :=
  let g := limitPhase x (1 - 1 / (j : ℝ))
  PeakPair g (q + 1 / (j : ℝ)) u ∧ PeakPair g q v

def LargeRatio (x : ℕ → ℝ) : Prop :=
  let g := limitPhase x 1
  ∃ (H : ℂ → ℝ) (z : ℕ → ℂ) (a C : ℝ),
    ContinuousOn H (Metric.closedBall 0 1) ∧
    (∀ w, ‖w‖ < 1 → H w = (g w).re) ∧
    a ∈ Icc 0 (2 * Real.pi) ∧ max (H 1) (H (-1)) < H (direction a) ∧
    ∀ᶠ q in atTop, ‖z q‖ < 1 ∧
      z q * deriv g (z q) = (q : ℂ) ∧
      ‖deriv g (z q)‖^16 * (1 - ‖z q‖)^9 ≤ C ∧
      (∃ c : ℝ → ℂ, OneTurn c ∧
        ∀ t ∈ Icc (0 : ℝ) 1, cost g q (c t) ≤ cost g q (z q)) ∧
      ((z q).im ≠ 0 →
        (∀ k : ℕ, 0 < k → ((z q)^k).im ≠ 0) ∧
        ∃ u v : ℕ → ℝ, Tendsto u atTop (𝓝 ((z q).re / ‖z q‖)) ∧
          Tendsto v atTop (𝓝 ((z q).re / ‖z q‖)) ∧
          ∀ᶠ j in atTop, PairAt x q j (u j) (v j))

theorem critical_of_large_ratio {Ω : Type*} {X : Ω → ℕ → ℝ} {ω : Ω}
    (h : LargeRatio (X ω)) :
    CriticalData (fun q j w => PairAt (X w) q j) ω := by
  obtain ⟨H,z,a,C,hc,he,ha,hgap,hs⟩ := h
  refine ⟨H,deriv (limitPhase (X ω) 1),z,direction a,C,hc,direction_norm a,hgap,
    hs.mono (fun _ hq => hq.1),hs.mono (fun _ hq => hq.2.1),
    hs.mono (fun _ hq => hq.2.2.1),?_,hs.mono (fun _ hq => hq.2.2.2.2)⟩
  filter_upwards [hs] with q hq
  exact height_on_ray ha he hq.1 hq.2.2.2.1

theorem select_from_contours {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℕ → ℝ}
    (h : ∀ᵐ ω ∂μ, LargeRatio (X ω)) (b : ℝ) (hb : b < 1) :
    ∃ q ≥ 1, ∃ L ≥ 3, ∃ j ≥ 2,
      b < μ.real {ω | ∃ u v, PairAt (X ω) q j u v ∧ chebU u (L-1) * chebCube v (L-3) < 0} :=
  select_outer (P := fun q j w => PairAt (X w) q j)
    (h.mono (fun _ hh => critical_of_large_ratio hh)) b hb

end Hopkins
