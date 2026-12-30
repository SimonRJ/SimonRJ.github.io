import Hopkins.PhaseDeriv
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Exceptional linear coefficients for a repeated critical root

At a multiple root of z (g′(z) + a) = q, one has z² g″(z) + q = 0.
The latter analytic equation is independent of a and is nonzero at zero.
Each of its countably many disk roots gives at most one linear coefficient.
-/
namespace Hopkins
open Filter Topology Set

/-- Analytic identity and the countable basis give a countable zero set. -/
theorem disk_zeros_countable {G : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ G (Metric.ball 0 1)) (hn : G 0 ≠ 0) :
    {z ∈ Metric.ball (0:ℂ) 1 | G z = 0}.Countable := by
  let S := {z ∈ Metric.ball (0:ℂ) 1 | G z = 0}
  have h (z : ℂ) (hz : z ∈ S) : ({z} : Set ℂ) ∈ 𝓝[S] z := by
    have hi : ∀ᶠ w in 𝓝[≠] z, G w ≠ 0 := by
      apply not_frequently.mp
      intro he
      have hall := hg.eqOn_zero_of_preconnected_of_frequently_eq_zero
        (convex_ball (0 : ℂ) 1).isPreconnected hz.1 he
      exact hn (hall (Metric.mem_ball_self zero_lt_one))
    change ∀ᶠ w in 𝓝[S] z, w ∈ ({z} : Set ℂ)
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [eventually_nhdsWithin_iff.mp hi] with w hw
    intro hs
    by_contra he
    exact hw he hs.2
  obtain ⟨T,_,hc,ht⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := fun z => {z}) h
  apply Set.Countable.mono _ hc
  intro z hz
  obtain ⟨w,hw,he⟩ := Set.mem_iUnion₂.mp (ht hz)
  exact (Set.mem_singleton_iff.mp he).symm ▸ hw

theorem countable_multiple_shifts {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (Metric.ball 0 1))
    {q : ℕ} (hq : 0 < q) :
    {a : ℝ | ∃ z ∈ Metric.ball (0:ℂ) 1, z * (deriv g z + (a:ℂ)) = (q:ℂ) ∧
      z ^ 2 * deriv (deriv g) z + (q : ℂ) = 0}.Countable := by
  let G (z : ℂ) := z ^ 2 * deriv (deriv g) z + (q : ℂ)
  have hg' : AnalyticOnNhd ℂ G (Metric.ball 0 1) :=
    ((analyticOnNhd_id.pow 2).mul hg.deriv.deriv).add analyticOnNhd_const
  have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hz : G 0 ≠ 0 := by simp [G,hq']
  apply Set.Countable.mono _ ((disk_zeros_countable hg' hz).image
    (fun z => ((q:ℂ) / z - deriv g z).re))
  rintro a ⟨z,hz,hza,he⟩
  refine ⟨z,⟨hz,he⟩,?_⟩
  have hne : z ≠ 0 := by
    intro he'
    rw [he', zero_mul] at hza
    exact hq' hza.symm
  have hd : (q:ℂ) / z = deriv g z + (a:ℂ) :=
    (div_eq_iff hne).mpr (by rw [mul_comm]; exact hza.symm)
  simp [hd]

/-- The extra scalar equation precisely detects vanishing of the derivative
at a critical root for nonzero q. -/
theorem multiple_critical_iff {g : ℂ → ℂ} {z : ℂ} (hg : AnalyticAt ℂ g z)
    {q : ℕ} (hq : 0 < q) (he : z * deriv g z = (q : ℂ)) :
    deriv (fun w => w * deriv g w) z = 0 ↔
      z ^ 2 * deriv (deriv g) z + (q : ℂ) = 0 := by
  have hz : z ≠ 0 := by
    intro h
    rw [h,zero_mul] at he
    exact Nat.cast_ne_zero.mpr hq.ne' he.symm
  have hmul := ((hasDerivAt_id' z).mul hg.deriv.differentiableAt.hasDerivAt).deriv
  have h : z ^ 2 * deriv (deriv g) z + (q : ℂ) =
      z * deriv (fun w => w * deriv g w) z := by
    rw [hmul,← he]
    ring
  rw [h,mul_eq_zero,or_iff_right hz]

end Hopkins
