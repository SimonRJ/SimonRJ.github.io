import Hopkins.InverseBase
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.ExtendFrom

/-!
# Continuous boundary values of a disk inverse

Take a cluster value over a fixed boundary argument. A small circle
around the value misses the entire fiber by isolated zeros. For a
sufficiently small cap of the disk, its lifted image must miss that
circle. The cap is convex and some lift lies in the circle by the
cluster property, so every lift of the cap lies inside the circle.
-/
namespace Hopkins
open Filter Topology Set Metric

variable {F ψ : ℂ → ℂ} {R r : ℝ}

/-- An analytic function with a disk inverse cannot be constant. -/
theorem DiskBranch.nonconstant (hp : DiskBranch F ψ R) (w : ℂ) :
    ¬ EqOn F (fun _ => w) (ball 0 1) := by
  intro h
  have he (z : ℂ) (hz : z ∈ ball (0:ℂ) R) : z = w :=
    (hp.2.2.2 z hz).symm.trans (h (hp.2.2.1 hz))
  have hR : 0 < R := hp.1
  have hhalf : ((R/2:ℝ):ℂ) ∈ ball (0:ℂ) R := by
    rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_of_nonneg (half_pos hR).le]
    exact half_lt_self hR
  exact (Complex.ofReal_ne_zero.mpr (half_pos hR).ne')
    ((he _ hhalf).trans (he _ (mem_ball_self hR)).symm)

private theorem isolating_circle (hp : DiskBranch F ψ R)
    (hF : AnalyticOnNhd ℂ F (ball 0 1)) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1)
    (w : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ ∈ Ioo (0:ℝ) ε, ∃ δ > 0, ∀ y ∈ ball w δ, y ∉ F '' sphere z ρ := by
  have hU := (convex_ball (0:ℂ) 1).isPreconnected
  have hne : ∀ᶠ u in 𝓝[≠] z, F u ≠ w :=
    ((hF z hz).eventually_eq_or_eventually_ne (analyticAt_const (v := w))).resolve_left
      (fun h => hp.nonconstant w (hF.eqOn_of_preconnected_of_eventuallyEq
        analyticOnNhd_const hU hz h))
  obtain ⟨d,hd,hsmall⟩ := Metric.mem_nhdsWithin_iff.mp hne
  obtain ⟨t,ht,hball⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hz)
  let ρ := min ε (min d t) / 2
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hs : ρ < min ε (min d t) :=
    half_lt_self (lt_min hε (lt_min hd ht))
  have st : sphere z ρ ⊆ ball (0:ℂ) 1 :=
    (sphere_subset_closedBall.trans (closedBall_subset_ball (hs.trans_le
      ((min_le_right _ _).trans (min_le_right _ _))))).trans hball
  have hi : IsCompact (F '' sphere z ρ) :=
    (isCompact_sphere z ρ).image_of_continuousOn (hF.continuousOn.mono st)
  have hm : w ∉ F '' sphere z ρ := by
    rintro ⟨u,hu,he⟩
    have hd' := mem_sphere.mp hu
    have hu' : u ∈ ball z d :=
      mem_ball.mpr (hd'.trans_lt (hs.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
    have hu'' : u ≠ z := dist_pos.mp (hd'.symm ▸ hρ)
    exact hsmall ⟨hu',hu''⟩ he
  obtain ⟨δ,hδ,ha⟩ := Metric.mem_nhds_iff.mp (hi.isClosed.isOpen_compl.mem_nhds hm)
  exact ⟨ρ,⟨hρ,hs.trans_le (min_le_left _ _)⟩,δ,hδ,fun _ hy => ha hy⟩

theorem DiskBranch.tendsto_boundary (hp : DiskBranch F ψ R)
    (hF : AnalyticOnNhd ℂ F (ball 0 1))
    (hr : r < 1) (hc : ∀ u ∈ ball (0:ℂ) R, ‖ψ u‖ ≤ r)
    {w : ℂ} (hw : w ∈ closedBall (0:ℂ) R) :
    ∃ z, Tendsto ψ (𝓝[ball 0 R] w) (𝓝 z) := by
  have cw : w ∈ closure (ball (0:ℂ) R) := by rwa [closure_ball _ hp.1.ne']
  haveI := mem_closure_iff_nhdsWithin_neBot.mp cw
  have ht : Tendsto ψ (𝓝[ball 0 R] w) (𝓟 (closedBall (0:ℂ) r)) := by
    apply tendsto_principal.mpr
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact mem_closedBall_zero_iff.mpr (hc u hu)
  obtain ⟨z,hz,hcluster⟩ := (isCompact_closedBall _ _).exists_mapClusterPt ht
  refine ⟨z, Metric.tendsto_nhdsWithin_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨ρ,hρ,δ,hδ,havoid⟩ := isolating_circle hp hF (closedBall_subset_ball hr hz) w hε
  have hsmall : ∀ᶠ u in 𝓝 z, dist u z < ρ := ball_mem_nhds _ hρ.1
  obtain ⟨v,hv,hv'⟩ := ((hcluster.frequently hsmall).and_eventually
    (show ∀ᶠ v in 𝓝[ball 0 R] w, v ∈ ball w δ ∩ ball 0 R from
      inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hδ)) self_mem_nhdsWithin)).exists
  refine ⟨δ,hδ,?_⟩
  intro u hu hud
  by_contra! hfar
  have hconn := ((convex_ball w δ).inter (convex_ball (0:ℂ) R)).isPreconnected
  have hcont : ContinuousOn (fun y => ‖ψ y - z‖) (ball w δ ∩ ball (0:ℂ) R) :=
    ((hp.2.1.continuousOn.mono inter_subset_right).sub continuousOn_const).norm
  rw [dist_eq_norm] at hv hfar
  obtain ⟨t,ht',he⟩ := hconn.intermediate_value hv' ⟨mem_ball.mpr hud,hu⟩ hcont
    (show ρ ∈ Icc ‖ψ v - z‖ ‖ψ u - z‖ from ⟨hv.le,hρ.2.le.trans hfar⟩)
  exact havoid t ht'.1 ⟨ψ t,mem_sphere_iff_norm.mpr he,hp.2.2.2 t ht'.2⟩

/-- The right inverse extends continuously and keeps its compact range
and its exact inverse equation over the entire closed disk. -/
theorem DiskBranch.closed_extension (hp : DiskBranch F ψ R)
    (hF : AnalyticOnNhd ℂ F (ball 0 1))
    (hr : r < 1) (hc : ∀ u ∈ ball (0:ℂ) R, ‖ψ u‖ ≤ r) :
    ∃ φ : ℂ → ℂ, ContinuousOn φ (closedBall 0 R) ∧ EqOn φ ψ (ball 0 R) ∧
      ∀ w ∈ closedBall (0:ℂ) R, ‖φ w‖ ≤ r ∧ F (φ w) = w := by
  have hcl := closure_ball (0:ℂ) hp.1.ne'
  let φ := extendFrom (ball 0 R) ψ
  refine ⟨φ,continuousOn_extendFrom hcl.symm.subset
    (fun _ hw => hp.tendsto_boundary hF hr hc hw),
    extendFrom_extends hp.2.1.continuousOn,?_⟩
  intro w hw
  haveI := mem_closure_iff_nhdsWithin_neBot.mp (hcl.symm.subset hw)
  have ht : Tendsto ψ (𝓝[ball 0 R] w) (𝓝 (φ w)) :=
    tendsto_extendFrom (hp.tendsto_boundary hF hr hc hw)
  have hlim : φ w ∈ closedBall (0:ℂ) r := by
    apply isClosed_closedBall.mem_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact mem_closedBall_zero_iff.mpr (hc u hu)
  refine ⟨mem_closedBall_zero_iff.mp hlim,?_⟩
  have hu := (hF _ (closedBall_subset_ball hr hlim)).continuousAt.tendsto.comp ht
  apply tendsto_nhds_unique hu
  apply (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with u hu'
  exact (hp.2.2.2 u hu').symm

end Hopkins
