import Hopkins.JoinReduction
import Hopkins.OuterArcs
import Hopkins.WindowLink
import Hopkins.LastEstimate

/-!
# Closure of the deterministic contour construction

This proves JoinContours outright. The maximum theorem below still
requires path oscillation for the random series and the comparison of
the two exact integrals on the core torus.
-/
namespace Hopkins
open Set Filter Topology Metric MeasureTheory

theorem join_contours : JoinContours := by
  intro g hg hg0 hs q hq z hz hchart
  obtain ⟨R,ψ,φ,v,hp,_,hcont,heq,hm,he,hv,hzv,hpv⟩ := hz.branch
  subst z
  obtain ⟨X,U,D,hc⟩ := hchart
  have hu := hpv.upper hg hg0 hp hcont he hv
  have hpos : 0 < (inverseMap g q (φ v)).im := by rwa [he _ (sphere_subset_closedBall hv)]
  have hh := lifted_cost hp.1 hq he hv
  exact join_selected_arcs hg hs hq hp hcont heq hm he hv hpv hc hu
    (outer_arcs hq hp.1 hv hu) (window_link hq hc hh hpos hg)

theorem peaks_of_oscillation [Palette] (h : PathOscillation) : InteriorPeaks :=
  interior_peaks_of_boundary h join_contours

attribute [local instance] Palette.one in
theorem rows_after_joining (h : PathOscillation) (e : IntegralComparison)
    (b : ℝ) (hb : b < 1) :
    ∃ q ≥ 1, ∃ L ≥ 3, ∃ j ≥ 2, ∀ᶠ n in atTop,
      OPAC038.Reduction.Valid n (actualRow q L j n) ∧ b < share n (actualRow q L j n) :=
  rows_from_estimates h join_contours e b hb

attribute [local instance] Palette.one in
theorem trace_limit_after_joining (h : PathOscillation) (e : IntegralComparison) :
    Tendsto traceMaximum atTop (𝓝 1) :=
  trace_limit_from_estimates h join_contours e

attribute [local instance] Palette.one in
theorem exceeds_after_joining (h : PathOscillation) (e : IntegralComparison) :
    ∀ᶠ n in atTop, 1 - 1 / Real.exp 1 < traceMaximum n :=
  (trace_limit_after_joining h e).eventually_const_lt
    (sub_lt_self _ (one_div_pos.mpr (Real.exp_pos _)))

attribute [local instance] Palette.one in
theorem supremum_after_joining (h : PathOscillation) (e : IntegralComparison) :
    IsLUB degreeMaxima 1 ∧ sSup degreeMaxima = 1 ∧ 1 ∉ degreeMaxima := by
  have hu : IsLUB degreeMaxima 1 := by
    constructor
    · rintro _ ⟨n,rfl⟩
      exact (traceMaximum_sandwich (Nat.succ_pos n)).2.2.le
    · intro b hb
      apply le_of_tendsto ((trace_limit_after_joining h e).comp (tendsto_add_atTop_nat 1))
      exact Eventually.of_forall fun n => hb (show traceMaximum (n+1) ∈ degreeMaxima from ⟨n,rfl⟩)
  exact ⟨hu,hu.csSup_eq (Set.range_nonempty _),one_not_attained⟩

end Hopkins
