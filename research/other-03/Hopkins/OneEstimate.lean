import Hopkins.Oscillation
import Hopkins.Joined

/-!
# One remaining analytical input for the follow-up maximum problem

Both the path oscillation estimate and the assembled contour are now
proved. These conclusions concern the specific exponential product law.
The quantitative comparison with the exact character integral remains
an explicit premise for every asymptotic statement on character rows.
-/
namespace Hopkins
open Filter Topology MeasureTheory

theorem model_interior_peaks [Palette] : InteriorPeaks :=
  peaks_of_oscillation path_oscillation

/-- The model uses outer probability. No choice of a random path is required. -/
theorem model_selection [Palette] (b : ℝ) (hb : b < 1) :
    ∃ q ≥ 1, ∃ L ≥ 3, ∃ j ≥ 2,
      b < model.real {ω | ∃ u v, PairAt (exponentialX ω) q j u v ∧
        chebU u (L-1) * chebCube v (L-3) < 0} :=
  select_after_joining path_oscillation join_contours b hb

attribute [local instance] Palette.one in
theorem rows_of_comparison (e : IntegralComparison) (b : ℝ) (hb : b < 1) :
    ∃ q ≥ 1, ∃ L ≥ 3, ∃ j ≥ 2, ∀ᶠ n in atTop,
      OPAC038.Reduction.Valid n (actualRow q L j n) ∧ b < share n (actualRow q L j n) :=
  rows_after_joining path_oscillation e b hb

attribute [local instance] Palette.one in
theorem trace_limit_of_comparison (e : IntegralComparison) :
    Tendsto traceMaximum atTop (𝓝 1) :=
  trace_limit_after_joining path_oscillation e

attribute [local instance] Palette.one in
theorem exceeds_of_comparison (e : IntegralComparison) :
    ∀ᶠ n in atTop, 1 - 1 / Real.exp 1 < traceMaximum n :=
  exceeds_after_joining path_oscillation e

attribute [local instance] Palette.one in
theorem supremum_of_comparison (e : IntegralComparison) :
    IsLUB degreeMaxima 1 ∧ sSup degreeMaxima = 1 ∧ 1 ∉ degreeMaxima :=
  supremum_after_joining path_oscillation e

end Hopkins
