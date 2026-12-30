import Hopkins.SimpleAt
import Hopkins.Cost
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Countability of simple critical-height ties under a real perturbation

There is no need to choose critical points as functions of the parameter.
At a simple point the displacement is bounded by a constant times the
change of parameter. Stationarity then gives a first-order formula for
the height of every nearby critical point. If two slopes differ, a tie
is isolated in the space of parameter and point pairs.
-/

noncomputable section
namespace Hopkins
open Filter Topology Set Asymptotics

private def addShift (g h : ℂ → ℂ) (a : ℝ) (z : ℂ) := g z + (a:ℂ) * h z

private theorem deriv_addShift {g h : ℂ → ℂ} (a : ℝ) {z : ℂ}
    (hg : AnalyticAt ℂ g z) (hh : AnalyticAt ℂ h z) :
    deriv (addShift g h a) z = deriv g z + (a:ℂ) * deriv h z :=
  (hg.differentiableAt.hasDerivAt.add
    (hh.differentiableAt.hasDerivAt.const_mul (a:ℂ))).deriv

private theorem simple_cost_linear {g h : ℂ → ℂ} {q : ℕ} {a : ℝ} {z : ℂ}
    (hg : AnalyticOnNhd ℂ g (Metric.ball 0 1)) (hh : AnalyticOnNhd ℂ h (Metric.ball 0 1))
    (hq : 0 < q) (hz : z ∈ Metric.ball (0:ℂ) 1) (hs : SimpleAt (addShift g h a) q z)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in 𝓝 z, ∀ b : ℝ, SimpleAt (addShift g h b) q u →
      (b = a → u = z) ∧
      |cost (addShift g h b) q u - cost (addShift g h a) q z - (b-a)*(h z).re| ≤
        ε * |b-a| := by
  let G := addShift g h a
  let F (u : ℂ) := u * deriv G u
  have ha : AnalyticAt ℂ G z := (hg z hz).add
    ((analyticAt_const (v := (a:ℂ))).mul (hh z hz))
  have hf : AnalyticAt ℂ F z := analyticAt_id.mul ha.deriv
  have hF : F z = q := hs.1
  have hl : (fun u => u-z) =O[𝓝 z] (fun u => F u - F z) :=
    hf.differentiableAt.hasDerivAt.isBigO_sub_rev hs.2
  have ho : (fun u => cost G q u - cost G q z) =o[𝓝 z] (fun u => F u - F z) := by
    simpa only [ContinuousLinearMap.zero_apply,sub_zero] using
      (cost_critical_deriv ha hq hs.1).isLittleO.trans_isBigO hl
  let C := ‖z * deriv h z‖ + 1
  have cp : 0 < C := by unfold C; positivity
  have hc : ∀ᶠ u in 𝓝 z, ‖u * deriv h u‖ < C :=
    ((continuousAt_id.mul (hh z hz).deriv.continuousAt).norm.tendsto).eventually_lt_const
      (show ‖z * deriv h z‖ < C by unfold C; linarith)
  have he : ∀ᶠ u in 𝓝 z, |(h u).re - (h z).re| < ε / 2 := by
    have t : Tendsto (fun u => (h u).re) (𝓝 z) (𝓝 (h z).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp (hh z hz).continuousAt.tendsto
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp t (ε / 2) (by positivity)
  obtain ⟨c,_,hbig⟩ := hl.exists_pos
  filter_upwards [Metric.isOpen_ball.eventually_mem hz,hbig.bound,hc,he,
    ho.def (by positivity : 0 < (ε / 2) / C)] with u hu hu' hcu heu hsu
  intro b hb
  have hd : F u - F z = ((a-b : ℝ) : ℂ) * (u * deriv h u) := by
    rw [hF, ← hb.1]
    change u * deriv (addShift g h a) u - u * deriv (addShift g h b) u = _
    rw [deriv_addShift a (hg u hu) (hh u hu),deriv_addShift b (hg u hu) (hh u hu),
      Complex.ofReal_sub]
    ring
  constructor
  · intro hba
    rw [hd,hba,sub_self,Complex.ofReal_zero,zero_mul,norm_zero,mul_zero] at hu'
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hu')
  have hsmall : |cost G q u - cost G q z| ≤ ε / 2 * |b-a| := by
    rw [Real.norm_eq_abs,hd,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm a] at hsu
    calc
      _ ≤ _ := hsu
      _ ≤ (ε/2)/C * (|b-a| * C) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcu.le (abs_nonneg _))
          (by positivity)
      _ = _ := by field_simp; ring
  have hex : cost (addShift g h b) q u - cost G q z - (b-a)*(h z).re =
      (cost G q u - cost G q z) + (b-a) * ((h u).re - (h z).re) := by
    simp [cost,G,addShift]
    ring
  change |cost (addShift g h b) q u - cost G q z - (b-a)*(h z).re| ≤ _
  rw [hex]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  have ir := mul_le_mul_of_nonneg_left heu.le (abs_nonneg (b-a))
  linarith only [hsmall,ir]

/-- Simple critical points with equal real height and distinct first
variations occur at only countably many real perturbation parameters. -/
theorem countable_tie_shifts {g h : ℂ → ℂ} {q : ℕ}
    (hg : AnalyticOnNhd ℂ g (Metric.ball 0 1)) (hh : AnalyticOnNhd ℂ h (Metric.ball 0 1))
    (hq : 0 < q) :
    {a : ℝ | ∃ z ∈ Metric.ball (0:ℂ) 1, ∃ w ∈ Metric.ball (0:ℂ) 1,
      SimpleAt (fun u => g u + (a:ℂ)*h u) q z ∧ SimpleAt (fun u => g u + (a:ℂ)*h u) q w ∧
      cost (fun u => g u + (a:ℂ)*h u) q z = cost (fun u => g u + (a:ℂ)*h u) q w ∧
      (h z).re ≠ (h w).re}.Countable := by
  let S := {p : ℝ × ℂ × ℂ | p.2.1 ∈ Metric.ball (0:ℂ) 1 ∧ p.2.2 ∈ Metric.ball (0:ℂ) 1 ∧
    SimpleAt (addShift g h p.1) q p.2.1 ∧ SimpleAt (addShift g h p.1) q p.2.2 ∧
    cost (addShift g h p.1) q p.2.1 = cost (addShift g h p.1) q p.2.2 ∧
    (h p.2.1).re ≠ (h p.2.2).re}
  haveI : DiscreteTopology S := by
    apply discreteTopology_subtype_iff.mpr
    rintro ⟨a,z,w⟩ ⟨hz,hw,hz',hw',hc,hd⟩
    let ε := |(h z).re - (h w).re| / 4
    have ep : 0 < ε := div_pos (abs_sub_pos.mpr hd) (by norm_num)
    have tz : Tendsto (fun p : ℝ × ℂ × ℂ => p.2.1) (𝓝 (a,z,w)) (𝓝 z) :=
      (continuous_fst.comp continuous_snd).continuousAt
    have tw : Tendsto (fun p : ℝ × ℂ × ℂ => p.2.2) (𝓝 (a,z,w)) (𝓝 w) :=
      (continuous_snd.comp continuous_snd).continuousAt
    rw [← disjoint_iff, disjoint_principal_right, ← eventually_mem_set,
      eventually_nhdsWithin_iff]
    filter_upwards [tz.eventually (simple_cost_linear hg hh hq hz hz' ep),
      tw.eventually (simple_cost_linear hg hh hq hw hw' ep)] with p hp hp'
    rintro hne ⟨_,_,hu,hv,ht,_⟩
    obtain ⟨huz,hcu⟩ := hp p.1 hu
    obtain ⟨hvw,hcv⟩ := hp' p.1 hv
    have hb : p.1 = a := by
      by_contra hb'
      have pos := mul_pos (abs_sub_pos.mpr hb') (abs_sub_pos.mpr hd)
      let b := p.1
      let d := cost (addShift g h p.1) q p.2.2 - cost (addShift g h a) q w
      have m : |b-a| * |(h z).re - (h w).re| ≤ ε * |b-a| + ε * |b-a| := by
        rw [ht,hc] at hcu
        rw [← abs_mul, show (b-a)*((h z).re - (h w).re) =
          (d - (b-a)*(h w).re) - (d - (b-a)*(h z).re) by ring]
        exact (abs_sub _ _).trans (add_le_add hcv hcu)
      dsimp only [ε,b] at m
      linarith only [m,pos]
    exact hne (Prod.ext hb (Prod.ext (huz hb) (hvw hb)))
  have cs : S.Countable :=
    countable_coe_iff.mp (TopologicalSpace.separableSpace_iff_countable.mp
      (inferInstance : TopologicalSpace.SeparableSpace S))
  apply (cs.image Prod.fst).mono
  rintro a ⟨z,hz,w,hw,hs⟩
  exact ⟨(a,z,w),⟨hz,hw,hs⟩,rfl⟩

end Hopkins
