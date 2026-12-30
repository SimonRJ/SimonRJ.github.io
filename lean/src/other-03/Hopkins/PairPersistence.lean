import Hopkins.SaddlePrefactor
import Hopkins.AffineLoop
import Hopkins.RealPhase
import Hopkins.MovingRoot
import Hopkins.CurvePersistence
import Hopkins.PeakCost

/-!
# Persistence of a pair on a single symmetric winding loop

A real affine change of coordinates sends the two old saddles to the
new ones simultaneously. Strict descent persists in neighborhoods of
the old parameter values. Compactness controls the rest of the loop.
-/
noncomputable section
namespace Hopkins
open Filter Topology Set Metric
open scoped ComplexConjugate

variable {g : ℂ → ℂ} {G : ℕ → ℂ → ℂ} {q u : ℝ} {Q : ℕ → ℝ}
  {z : ℂ} {w : ℕ → ℂ}

theorem peak_moved {c : ℝ → ℂ} {t : ℝ}
    (hz : 0 < z.im) (hw : Tendsto w atTop (𝓝 z))
    (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hG : ∀ᶠ i in atTop, AnalyticOnNhd ℂ (G i) (ball 0 1))
    (hl : TendstoLocallyUniformlyOn G g atTop (ball 0 1))
    (hQ : Tendsto Q atTop (𝓝 q)) (hp : PeakAt c g q t)
    (hb : ‖c t‖ ∈ Ioo (0:ℝ) 1)
    (he : ∀ᶠ i in atTop, movePoint z (w i) (c t) *
      deriv (G i) (movePoint z (w i) (c t)) = (Q i : ℂ)) :
    ∀ᶠ i in atTop, PeakAt (movePoint z (w i) ∘ c) (G i) (Q i) t := by
  have hn := move_cost_negative hz hw hg hG hl hQ hp.1
    (norm_pos_iff.mp hb.1) hb.2 hp.2.2.2
  have ht : Tendsto (fun i : ℕ => (i,t)) atTop (atTop ×ˢ 𝓝 t) :=
    tendsto_id.prodMk tendsto_const_nhds
  filter_upwards [he,ht.eventually hn,
    (Complex.continuous_im.continuousAt.tendsto.comp hw).eventually_const_lt hz]
    with i hi hs hwi
  exact ⟨contDiffAt_movePoint hp.1 _ _,deriv_movePoint_ne_zero hz hwi hp.2.1,hi,hs.2.2⟩

theorem PeakWitness.stable
    (h : PeakWitness g q u z) (hw : Tendsto w atTop (𝓝 z))
    (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hG : ∀ᶠ i in atTop, AnalyticOnNhd ℂ (G i) (ball 0 1))
    (hl : TendstoLocallyUniformlyOn G g atTop (ball 0 1))
    (hconj : ∀ᶠ i in atTop, ∀ x ∈ ball (0:ℂ) 1, G i (conj x) = conj (G i x))
    (hQ : Tendsto Q atTop (𝓝 q))
    (he : ∀ᶠ i in atTop, w i ∈ ball (0:ℂ) 1 ∧ w i * deriv (G i) (w i) = (Q i:ℂ)) :
    ∀ᶠ i in atTop, PeakWitness (G i) (Q i) ((w i).re / ‖w i‖) (w i) := by
  obtain ⟨c,hc,hd,hs,t,ht,hz,hpos,_,hp,hp',_,hm⟩ := h
  have ht' : t ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self ht
  have ht'' : 1-t ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.2.le,sub_le_self _ ht.1.le⟩
  let C (i : ℕ) := movePoint z (w i) ∘ c
  have hc' : ∀ᶠ i in atTop, OneTurn (C i) := hc.movePoint_eventually hpos hw
  have hs' (i : ℕ) (s : ℝ) (hs₀ : s ∈ Icc (0:ℝ) 1) :
      C i (1-s) = conj (C i s) := by
    simp only [C,Function.comp_apply,hs s hs₀,movePoint_conj]
  have hct (i : ℕ) : C i t = w i := by
    simp only [C,Function.comp_apply,hz,movePoint_self hpos]
  have hs'' : ∀ᶠ i in atTop, ∀ s ∈ Icc (0:ℝ) 1,
      cost (G i) (Q i) (C i (1-s)) = cost (G i) (Q i) (C i s) := by
    filter_upwards [hc',hconj] with i hi hh
    intro s hst
    rw [hs' i s hst,cost,cost,hh _ (mem_ball_zero_iff.mpr (hi.disk s hst).2)]
    simp
  have hpt : ∀ᶠ i in atTop, PeakAt (C i) (G i) (Q i) t := by
    apply peak_moved hpos hw hg hG hl hQ hp (hc.disk _ ht')
    filter_upwards [he] with i hi
    simpa only [hz,movePoint_self hpos] using hi.2
  have hpt' : ∀ᶠ i in atTop, PeakAt (C i) (G i) (Q i) (1-t) := by
    apply peak_moved hpos hw hg hG hl hQ hp' (hc.disk _ ht'')
    filter_upwards [he,hG,hconj] with i hi ha hb
    rw [hs _ ht', hz,movePoint_conj,movePoint_self hpos,
      deriv_conj ha hb (mem_ball_zero_iff.mp hi.1),← map_mul,hi.2,Complex.conj_ofReal]
  have hstat : ∀ᶠ i in atTop, deriv (fun s => cost (G i) (Q i) (C i s)) t = 0 := by
    filter_upwards [hG,hpt,hc'] with i ha hh hi
    exact cost_first_zero (ha _ (mem_ball_zero_iff.mpr (hi.disk _ ht').2))
      (hh.1.differentiableAt (by decide)) (norm_pos_iff.mp (hi.disk _ ht').1) hh.2.2.1
  have hneg := move_cost_negative hpos hw hg hG hl hQ hp.1
    (norm_pos_iff.mp (hc.disk _ ht').1) (hc.disk _ ht').2 hp.2.2.2
  rw [← hz] at hm
  have gap := peak_gap_within (F := fun s => cost g q (c s))
    (G := fun i s => cost (G i) (Q i) (C i s)) ht hm
    (move_cost_limit hg hl hQ hc hpos hw) hs'' hstat hneg
  filter_upwards [hc',hpt,hpt',hs'',gap,
    (Complex.continuous_im.continuousAt.tendsto.comp hw).eventually_const_lt hpos]
    with i hi ha hb hh hgap hwi
  refine ⟨C i,hi,contDiffOn_movePoint hd _ _,hs' i,t,ht,hct i,hwi,rfl,ha,hb,?_,?_⟩
  · rw [hh _ ht',hct]
  · simpa only [hct] using hgap

theorem PeakWitness.persist
    (h : PeakWitness g q u z) (hq : 0 < q)
    (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hG : ∀ᶠ i in atTop, AnalyticOnNhd ℂ (G i) (ball 0 1))
    (hl : TendstoLocallyUniformlyOn G g atTop (ball 0 1))
    (hconj : ∀ᶠ i in atTop, ∀ x ∈ ball (0:ℂ) 1, G i (conj x) = conj (G i x))
    (hQ : Tendsto Q atTop (𝓝 q)) :
    ∃ w : ℕ → ℂ, Tendsto w atTop (𝓝 z) ∧
      ∀ᶠ i in atTop, PeakWitness (G i) (Q i) ((w i).re / ‖w i‖) (w i) := by
  obtain ⟨hd,_,_,he⟩ := h.data
  obtain ⟨w,hw,hwe⟩ := moving_critical hg hG hl hq hQ hd he
  exact ⟨w,hw,h.stable hw hg hG hl hconj hQ hwe⟩

end Hopkins
