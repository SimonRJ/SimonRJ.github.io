import Hopkins.PhaseDeriv
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Convergence of critical points on the open disk

Use the minimum modulus principle on small disks about the chosen root.
A nonzero limiting ratio rules out an identically zero residual. There
is no simplicity assumption in the root existence step.
-/
noncomputable section
namespace Hopkins
open Set Filter Topology Metric

theorem zero_in_disk {f : ℂ → ℂ} {z : ℂ} {r ε : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (closedBall z r)) (hz : ‖f z‖ < ε)
    (hs : ∀ w ∈ sphere z r, ε ≤ ‖f w‖) : ∃ w ∈ closedBall z r, f w = 0 := by
  by_contra! h
  have hd : DiffContOnCl ℂ (fun w => (f w)⁻¹) (closedBall z r) := by
    apply DifferentiableOn.diffContOnCl
    rw [isClosed_closedBall.closure_eq]
    exact hf.inv h
  have hp := (norm_nonneg _).trans_lt hz
  have hb : ‖(f z)⁻¹‖ ≤ ε⁻¹ :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_closedBall hd
      (fun w hw => by rw [norm_inv]; exact inv_anti₀ hp (hs w (frontier_closedBall_subset_sphere hw)))
      (subset_closure (mem_closedBall_self hr.le))
  rw [norm_inv] at hb
  exact (not_le.mpr ((inv_lt_inv₀ hp (norm_pos_iff.mpr (h z (mem_closedBall_self hr.le)))).mpr hz)) hb

theorem moving_zero {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (ball 0 1)) (h0 : g 0 ≠ 0)
    (hF : ∀ᶠ i in atTop, DifferentiableOn ℂ (F i) (ball 0 1))
    (hu : TendstoLocallyUniformlyOn F g atTop (ball 0 1))
    {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) (he : g z = 0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∃ w ∈ ball (0:ℂ) 1, F i w = 0 ∧ dist w z < ε := by
  have hi : ∀ᶠ w in 𝓝[≠] z, g w ≠ 0 := by
    apply not_frequently.mp
    intro h
    exact h0 (hg.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball (0:ℂ) 1).isPreconnected hz h (mem_ball_self zero_lt_one))
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (inter_mem (isOpen_ball.mem_nhds hz) (ball_mem_nhds z hε))
      (eventually_nhdsWithin_iff.mp hi))
  have hs : closedBall z r ⊆ ball 0 1 := fun _ hw => (hsub hw).1.1
  have hs' : sphere z r ⊆ ball 0 1 := sphere_subset_closedBall.trans hs
  obtain ⟨v,hv,hmin⟩ := (isCompact_sphere z r).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hr.le) (hg.continuousOn.norm.mono hs')
  have hn : 0 < ‖g v‖ := by
    apply norm_pos_iff.mpr ((hsub (sphere_subset_closedBall hv)).2 _)
    show v ≠ z
    exact dist_pos.mp ((mem_sphere.mp hv).symm ▸ hr)
  have ht := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hu
    (closedBall z r) hs (isCompact_closedBall _ _)
  filter_upwards [hF,Metric.tendstoUniformlyOn_iff.mp ht (‖g v‖/2) (by positivity)] with i hd hb
  have hbz := hb z (mem_closedBall_self hr.le)
  rw [he,dist_zero_left] at hbz
  obtain ⟨w,hw,hw'⟩ := zero_in_disk hr (hd.mono hs) hbz (fun u hu' => by
    have h₁ := hb u (sphere_subset_closedBall hu')
    rw [dist_eq_norm] at h₁
    have h₂ : ‖g v‖ ≤ ‖g u‖ := hmin hu'
    linarith only [norm_sub_norm_le (g u) (F i u),h₁,h₂])
  exact ⟨w,hs hw,hw',(hsub hw).1.2⟩

theorem select_near {P : ℕ → ℂ → Prop} {z : ℂ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∃ w, P i w ∧ dist w z < ε) :
    ∃ w : ℕ → ℂ, Tendsto w atTop (𝓝 z) ∧ ∀ᶠ i in atTop, P i (w i) := by
  let S (i : ℕ) := (fun w => dist w z) '' {w | P i w}
  have sel (i : ℕ) : ∃ w : ℂ, (S i).Nonempty →
      P i w ∧ dist w z < sInf (S i) + 1 / (i + 1 : ℝ) := by
    by_cases hs : (S i).Nonempty
    · obtain ⟨_,⟨w,hw,rfl⟩,hd⟩ := exists_lt_of_csInf_lt hs
        (lt_add_of_pos_right (sInf (S i)) (by positivity : 0 < 1 / (i + 1 : ℝ)))
      exact ⟨w, fun _ => ⟨hw,hd⟩⟩
    · exact ⟨z,fun he => (hs he).elim⟩
  choose w hw using sel
  refine ⟨w, Metric.tendsto_nhds.mpr ?_, ?_⟩
  · intro ε hε
    have hp : 0 < ε/2 := by positivity
    filter_upwards [h _ hp,tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hp]
      with i hi hn
    obtain ⟨u,hu,hd⟩ := hi
    have hmem : dist u z ∈ S i := ⟨u,hu,rfl⟩
    have hl : sInf (S i) ≤ dist u z :=
      csInf_le ⟨0,by rintro _ ⟨a,_,rfl⟩; exact dist_nonneg⟩ hmem
    exact (hw i ⟨_,hmem⟩).2.trans (by linarith)
  · filter_upwards [h 1 zero_lt_one] with i hi
    obtain ⟨u,hu,_⟩ := hi
    exact (hw i ⟨_,u,hu,rfl⟩).1

/-- Persistence of roots of the actual saddle equation. -/
theorem moving_critical {G : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {Q : ℕ → ℝ} {q : ℝ}
    (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hG : ∀ᶠ i in atTop, AnalyticOnNhd ℂ (G i) (ball 0 1))
    (hu : TendstoLocallyUniformlyOn G g atTop (ball 0 1))
    (hq : 0 < q) (hQ : Tendsto Q atTop (𝓝 q)) {z : ℂ} (hz : ‖z‖ < 1)
    (he : z * deriv g z = (q:ℂ)) :
    ∃ w : ℕ → ℂ, Tendsto w atTop (𝓝 z) ∧
      ∀ᶠ i in atTop, w i ∈ ball (0:ℂ) 1 ∧ w i * deriv (G i) (w i) = (Q i : ℂ) := by
  let f := fun w : ℂ => w * deriv g w - (q:ℂ)
  let F := fun i (w : ℂ) => w * deriv (G i) w - (Q i : ℂ)
  have ha : AnalyticOnNhd ℂ f (ball 0 1) :=
    fun u h => ((analyticAt_id (𝕜 := ℂ)).mul (hg.deriv u h)).sub analyticAt_const
  have hF : ∀ᶠ i in atTop, DifferentiableOn ℂ (F i) (ball 0 1) :=
    hG.mono fun _ h => (differentiableOn_id.mul h.deriv.differentiableOn).sub
      (differentiableOn_const _)
  have hd := hu.deriv (hG.mono fun _ h => h.differentiableOn) isOpen_ball
  have hlim : TendstoLocallyUniformlyOn F f atTop (ball 0 1) := by
    apply Metric.tendstoLocallyUniformlyOn_iff.mpr
    intro ε hε x hx
    have hp := half_pos hε
    obtain ⟨V,hV,hb⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp hd (ε/2) hp x hx
    refine ⟨V ∩ ball 0 1,inter_mem hV self_mem_nhdsWithin,?_⟩
    have hq' := (Complex.continuous_ofReal.continuousAt.tendsto.comp hQ)
    filter_upwards [hb,Metric.tendsto_nhds.mp hq' _ hp] with i hi hqi
    intro w hw
    have hl : ‖w‖ < 1 := mem_ball_zero_iff.mp hw.2
    have hj := hi w hw.1
    rw [dist_eq_norm] at hj
    rw [dist_comm,dist_eq_norm] at hqi
    simp only [F,f,dist_eq_norm]
    rw [sub_sub_sub_comm,← mul_sub]
    refine (norm_sub_le _ _).trans_lt ?_
    rw [norm_mul]
    exact (add_lt_add ((mul_le_of_le_one_left (norm_nonneg _) hl.le).trans_lt hj)
      hqi).trans_eq (add_halves ε)
  have h0 : f 0 ≠ 0 := by simp [f,hq.ne']
  apply select_near (P := fun i w => w ∈ ball (0:ℂ) 1 ∧ w * deriv (G i) w = (Q i:ℂ))
  intro ε hε
  filter_upwards [moving_zero ha h0 hF hlim (mem_ball_zero_iff.mpr hz)
    (sub_eq_zero.mpr he) ε hε] with i hi
  obtain ⟨w,hw,hzero,hclose⟩ := hi
  exact ⟨w,⟨hw,sub_eq_zero.mp hzero⟩,hclose⟩

end Hopkins
