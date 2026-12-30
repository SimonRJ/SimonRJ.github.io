import Hopkins.CurveCost
import Hopkins.MoveDeriv

/-!
# Strict real curvature on perturbed arcs

The curvature is stable jointly in the index of the perturbed phase and
the real arc parameter. This gives a single open interval on which every
sufficiently late real height has a strictly negative second derivative.
-/
namespace Hopkins
open Filter Topology Set

private theorem local_uniform_fst {g : ℂ → ℂ} {G : ℕ → ℂ → ℂ} {t : ℝ}
    (hl : TendstoLocallyUniformlyOn G g atTop (Metric.ball 0 1)) :
    TendstoLocallyUniformlyOn (fun p : ℕ × ℝ => G p.1) g (atTop ×ˢ 𝓝 t)
      (Metric.ball 0 1) := by
  intro u hu x hx
  obtain ⟨s,hs,he⟩ := hl u hu x hx
  exact ⟨s,hs,tendsto_fst.eventually he⟩

theorem move_cost_second {g : ℂ → ℂ} {G : ℕ → ℂ → ℂ} {q t : ℝ} {Q : ℕ → ℝ}
    {z : ℂ} {w : ℕ → ℂ} {c : ℝ → ℂ}
    (hz : 0 < z.im) (hw : Tendsto w atTop (𝓝 z))
    (hg : AnalyticOnNhd ℂ g (Metric.ball 0 1))
    (hG : ∀ᶠ i in atTop, AnalyticOnNhd ℂ (G i) (Metric.ball 0 1))
    (hl : TendstoLocallyUniformlyOn G g atTop (Metric.ball 0 1))
    (hQ : Tendsto Q atTop (𝓝 q)) (hc : ContDiffAt ℝ 2 c t)
    (hn : c t ≠ 0) (hb : ‖c t‖ < 1) :
    let F := fun i s => cost (G i) (Q i) (movePoint z (w i) (c s))
    (∀ᶠ p : ℕ × ℝ in atTop ×ˢ 𝓝 t,
      DifferentiableAt ℝ (F p.1) p.2 ∧ DifferentiableAt ℝ (deriv (F p.1)) p.2) ∧
    Tendsto (fun p : ℕ × ℝ => deriv (deriv (F p.1)) p.2)
      (atTop ×ˢ 𝓝 t) (𝓝 (deriv (deriv (fun s => cost g q (c s))) t)) := by
  let f := fun i s => movePoint z (w i) (c s)
  let y := fun p : ℕ × ℝ => f p.1 p.2
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 t
  obtain ⟨hf,hy,hy',hy''⟩ := movePoint_c2 hz hw hc
  have hb' : c t ∈ Metric.ball (0:ℂ) 1 := mem_ball_zero_iff.mpr hb
  have hin : ∀ᶠ p in l, y p ∈ Metric.ball (0:ℂ) 1 :=
    hy.eventually (Metric.isOpen_ball.mem_nhds hb')
  have hne : ∀ᶠ p in l, y p ≠ 0 := hy.eventually (eventually_ne_nhds hn)
  have ha : ∀ᶠ p in l, AnalyticAt ℂ (G p.1) (y p) := by
    filter_upwards [hin,(tendsto_fst (g := 𝓝 t)).eventually hG] with p hp hp'
    exact hp' _ hp
  refine ⟨?_,?_⟩
  · filter_upwards [ha,hne,hf] with p hp hn' hc'
    exact ⟨(cost_has_first (c := f p.1) (t := p.2) hp
      (hc'.differentiableAt (by norm_num)) hn' (Q p.1)).differentiableAt,
      (cost_has_second (c := f p.1) (t := p.2) hp hc' hn' (Q p.1)).differentiableAt⟩
  have hd₁ : TendstoLocallyUniformlyOn (fun i => deriv (G i)) (deriv g)
      atTop (Metric.ball 0 1) :=
    hl.deriv (hG.mono fun _ h => h.differentiableOn) Metric.isOpen_ball
  have hd₂ : TendstoLocallyUniformlyOn (fun i => deriv (deriv (G i))) (deriv (deriv g))
      atTop (Metric.ball 0 1) :=
    hd₁.deriv (hG.mono fun _ h => h.deriv.differentiableOn) Metric.isOpen_ball
  have hyt : Tendsto y l (𝓝[Metric.ball (0:ℂ) 1] (c t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hy, hin⟩
  have hd := (local_uniform_fst hd₁).tendsto_comp (hg.deriv.continuousOn _ hb') hb' hyt
  have hd' := (local_uniform_fst hd₂).tendsto_comp (hg.deriv.deriv.continuousOn _ hb') hb' hyt
  have hq : Tendsto (fun p : ℕ × ℝ => (Q p.1 : ℂ)) l (𝓝 (q : ℂ)) :=
    (hQ.comp tendsto_fst).ofReal
  have hleft := ((hd'.mul hy').add ((hq.mul hy').div (hy.pow 2) (pow_ne_zero 2 hn))).mul hy'
  have hright := (hd.sub (hq.div hy hn)).mul hy''
  rw [cost_second_eq (hg _ hb') hc hn]
  apply (Complex.continuous_re.continuousAt.tendsto.comp (hleft.add hright)).congr'
  filter_upwards [ha,hne,hf] with p hp hn' hc'
  exact (cost_second_eq (q := Q p.1) (c := f p.1) (t := p.2) hp hc' hn').symm

theorem move_cost_negative {g : ℂ → ℂ} {G : ℕ → ℂ → ℂ} {q t : ℝ} {Q : ℕ → ℝ}
    {z : ℂ} {w : ℕ → ℂ} {c : ℝ → ℂ}
    (hz : 0 < z.im) (hw : Tendsto w atTop (𝓝 z))
    (hg : AnalyticOnNhd ℂ g (Metric.ball 0 1))
    (hG : ∀ᶠ i in atTop, AnalyticOnNhd ℂ (G i) (Metric.ball 0 1))
    (hl : TendstoLocallyUniformlyOn G g atTop (Metric.ball 0 1))
    (hQ : Tendsto Q atTop (𝓝 q)) (hc : ContDiffAt ℝ 2 c t)
    (hn : c t ≠ 0) (hb : ‖c t‖ < 1)
    (hneg : deriv (deriv (fun s => cost g q (c s))) t < 0) :
    let F := fun i s => cost (G i) (Q i) (movePoint z (w i) (c s))
    ∀ᶠ p : ℕ × ℝ in atTop ×ˢ 𝓝 t,
      DifferentiableAt ℝ (F p.1) p.2 ∧ DifferentiableAt ℝ (deriv (F p.1)) p.2 ∧
        deriv (deriv (F p.1)) p.2 < 0 := by
  obtain ⟨hd,hl'⟩ := move_cost_second hz hw hg hG hl hQ hc hn hb
  filter_upwards [hd, hl'.eventually_lt_const hneg] with p hp hp'
  exact ⟨hp.1,hp.2,hp'⟩

end Hopkins
