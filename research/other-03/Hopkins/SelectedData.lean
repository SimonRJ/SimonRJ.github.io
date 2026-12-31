import Hopkins.SelectedPair

/-!
# Generic inverse selection at large positive integer ratios

A deterministic theorem. The assumptions concern a single phase,
boundary oscillation and separation of its critical heights. The
maximal branch, its compact range, its continuous boundary extension,
and exactly one selected conjugate pair are conclusions.
-/
namespace Hopkins
open Set Metric Filter Topology
open scoped ComplexConjugate

structure SelectedData (g : ℂ → ℂ) (q : ℕ) (z : ℂ) : Prop where
  disk : ‖z‖ < 1
  positive : 0 < z.im
  simple : SimpleAt g q z
  branch : ∃ (R : ℝ) (ψ φ : ℂ → ℂ) (v : ℂ),
    DiskBranch (inverseMap g q) ψ R ∧
    (∀ S χ, DiskBranch (inverseMap g q) χ S → S ≤ R) ∧
    ContinuousOn φ (closedBall 0 R) ∧ EqOn φ ψ (ball 0 R) ∧
    MapsTo φ (closedBall 0 R) (ball 0 1) ∧
    (∀ y ∈ closedBall (0:ℂ) R, inverseMap g q (φ y) = y) ∧
    v ∈ sphere (0:ℂ) R ∧ z = φ v ∧ SelectedPair g q R φ v

/-- This intermediate assertion keeps a chosen point tied to one
specific inverse branch, before ruling out real critical points. -/
private def BoundaryChoice (g : ℂ → ℂ) (H : ℂ → ℝ) (w : ℂ) (q : ℕ) (z : ℂ) : Prop :=
  ‖z‖ < 1 ∧ z * deriv g z = (q:ℂ) ∧
  (∃ a ∈ Ioc (0:ℝ) 1, saddleHeight H q ((a:ℂ)*w) ≤ saddleHeight H q z) ∧
  ∃ (R : ℝ) (ψ φ : ℂ → ℂ) (v : ℂ),
    DiskBranch (inverseMap g q) ψ R ∧
    (∀ S χ, DiskBranch (inverseMap g q) χ S → S ≤ R) ∧
    ContinuousOn φ (closedBall 0 R) ∧ EqOn φ ψ (ball 0 R) ∧
    MapsTo φ (closedBall 0 R) (ball 0 1) ∧
    (∀ y ∈ closedBall (0:ℂ) R, inverseMap g q (φ y) = y) ∧
    v ∈ sphere (0:ℂ) R ∧ z = φ v ∧ deriv (inverseMap g q) (φ v) = 0

private theorem choose_boundary {g : ℂ → ℂ} {H : ℂ → ℝ} {w : ℂ}
    (hg : AnalyticOnNhd ℂ g (ball 0 1)) (hg0 : g 0 = 0)
    (hH : ∀ z, ‖z‖ < 1 → H z = (g z).re) (hw : ‖w‖ = 1)
    (hn : NoFlatPath g) (q : ℕ) :
    ∃ z, 0 < q → BoundaryChoice g H w q z := by
  by_cases hq : 0 < q
  · obtain ⟨R,ψ,hp,hmax⟩ := exists_maximal_branch hg hg0 hq
    obtain ⟨φ,hcont,heq,hm,he,v,hv,hd⟩ := hp.selected_boundary hg hq hmax hn
    have hv' := sphere_subset_closedBall hv
    have hcrit := (inverseMap_deriv_zero_iff hg hq (hm hv')).mp hd
    have hz := mem_ball_zero_iff.mp (hm hv')
    obtain ⟨r,hr,hb⟩ := inverse_nonescape_of_holomorphic hq hp.1 hg.continuousOn
      hp.2.1 hp.2.2.1 hp.2.2.2 hn
    have hf : ‖inverseMap g q (φ v)‖ = R := by
      rw [he v hv']
      simpa only [mem_sphere,dist_zero_right] using hv
    have hray := hp.ray_height hg hq hr.2 hb hH hw hz hf
    exact ⟨φ v,fun _ => ⟨hz,hcrit,hray,R,ψ,φ,v,hp,hmax,hcont,heq,hm,he,hv,rfl,hd⟩⟩
  · exact ⟨0,fun h => (hq h).elim⟩

/-- For each sufficiently large positive integer ratio, the boundary
selects precisely one conjugate pair. No prechosen saddle or contour
hypothesis is used. -/
theorem eventual_selected {g : ℂ → ℂ} {H : ℂ → ℝ} {w : ℂ}
    (hg : AnalyticOnNhd ℂ g (ball 0 1)) (hg0 : g 0 = 0)
    (hs : ∀ z ∈ ball (0:ℂ) 1, g (conj z) = conj (g z))
    (htie : ∀ q : ℕ, 0 < q → ∀ z ∈ ball (0:ℂ) 1, ∀ u ∈ ball (0:ℂ) 1,
      z * deriv g z = (q:ℂ) → u * deriv g u = (q:ℂ) →
      cost g q z = cost g q u → u = z ∨ u = conj z)
    (hsimple : ∀ q : ℕ, 0 < q → ∀ z ∈ ball (0:ℂ) 1, z * deriv g z = (q:ℂ) →
      deriv (fun u => u * deriv g u) z ≠ 0)
    (hc : ContinuousOn H (closedBall 0 1)) (hH : ∀ z, ‖z‖ < 1 → H z = (g z).re)
    (hw : ‖w‖ = 1) (hgap : max (H 1) (H (-1)) < H w) (hn : NoFlatPath g) :
    ∀ᶠ q in atTop, ∃ z, SelectedData g q z := by
  choose z hz using choose_boundary hg hg0 hH hw hn
  have hchoice := (eventually_gt_atTop (0:ℕ)).mono (fun q hq => hz q hq)
  have hnr := eventual_nonreal_of_continuity hg hc hH hw hgap
    (hchoice.mono (fun _ h => h.1)) (hchoice.mono (fun _ h => h.2.1))
    (hchoice.mono (fun _ h => h.2.2.1))
  filter_upwards [eventually_gt_atTop (0:ℕ),hchoice,hnr] with q hq h hnon
  obtain ⟨R,ψ,φ,v,hp,hmax,hcont,heq,hm,he,hv,hzv,hd⟩ := h.2.2.2
  rw [hzv] at hnon
  obtain ⟨u,hu,hpos,_,hpair⟩ :=
    hp.selected_pair hg hq hs hcont heq hm he (htie q hq) hv hd hnon
  have hpu := hm (sphere_subset_closedBall hu)
  have hcrit := (inverseMap_deriv_zero_iff hg hq hpu).mp hpair.critical
  exact ⟨φ u,⟨mem_ball_zero_iff.mp hpu,hpos,⟨hcrit,hsimple q hq _ hpu hcrit⟩,
    ⟨R,ψ,φ,u,hp,hmax,hcont,heq,hm,he,hu,rfl,hpair⟩⟩⟩

end Hopkins
