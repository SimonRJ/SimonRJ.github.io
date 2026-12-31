import Hopkins.PeakGap
import Hopkins.MovePoint

/-!
# Joint convergence of contour heights

The endpoint parameters require one-sided limits, since a winding loop
is only assumed continuous on the closed interval.
-/
namespace Hopkins
open Filter Topology Set

theorem move_cost_limit {g : ℂ → ℂ} {G : ℕ → ℂ → ℂ} {q : ℝ} {Q : ℕ → ℝ}
    {c : ℝ → ℂ} {z : ℂ} {w : ℕ → ℂ}
    (hg : AnalyticOnNhd ℂ g (Metric.ball (0:ℂ) 1))
    (hG : TendstoLocallyUniformlyOn G g atTop (Metric.ball (0:ℂ) 1))
    (hQ : Tendsto Q atTop (𝓝 q)) (hc : OneTurn c) (hz : 0 < z.im)
    (hw : Tendsto w atTop (𝓝 z)) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    Tendsto (fun p : ℕ × ℝ => cost (G p.1) (Q p.1) (movePoint z (w p.1) (c p.2)))
      (atTop ×ˢ 𝓝[Icc (0:ℝ) 1] s) (𝓝 (cost g q (c s))) := by
  let l := (atTop : Filter ℕ) ×ˢ 𝓝[Icc (0:ℝ) 1] s
  have hu : Tendsto (fun p : ℕ × ℝ => movePoint z (w p.1) (c p.2)) l (𝓝 (c s)) :=
    tendsto_movePoint hz (hw.comp tendsto_fst) ((hc.cont s hs).tendsto.comp tendsto_snd)
  have hd := mem_ball_zero_iff.mpr (hc.disk s hs).2
  have ht : TendstoLocallyUniformlyOn (fun p : ℕ × ℝ => G p.1) g l (Metric.ball (0:ℂ) 1) := by
    intro S hS x hx
    obtain ⟨U,hU,h⟩ := hG S hS x hx
    exact ⟨U,hU,h.prod_inl _⟩
  have hu' := hu
  rw [← nhdsWithin_eq_nhds.mpr (Metric.isOpen_ball.mem_nhds hd)] at hu'
  have hm := ht.tendsto_comp (hg.continuousOn _ hd) hd hu'
  exact ((Complex.continuous_re.tendsto _).comp hm).sub
    ((hQ.comp tendsto_fst).mul (hu.norm.log (hc.disk s hs).1.ne'))

end Hopkins
