import Hopkins.ArcData

/-! Reflection of the completed half-arc into a smooth winding-one contour.
The half-arc is constant beyond both endpoints, so the reflected formula
is a single smooth expression and agrees with each half exactly. -/
noncomputable section
namespace Hopkins
open Filter Set Topology Metric
open scoped ComplexConjugate

theorem double_arc {g : ℂ → ℂ} {q : ℕ} {R : ℝ} {x y z : ℂ} {U : ℂ → ℂ}
    (h : PeakLink (ArcSafe g q R) x y U)
    (hx : x.im = 0) (hy : y.im = 0)
    (hx' : 0 < (inverseMap g q x).re) (hy' : (inverseMap g q y).re < 0)
    (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hr : ∀ z ∈ ball (0:ℂ) 1, g (conj z) = conj (g z))
    (hU : U 0 = z) (hz : ‖z‖ ∈ Ioo (0:ℝ) 1) (hu : 0 < (inverseMap g q z).im) :
    ∃ c : ℝ → ℂ, OneTurn c ∧ ContDiff ℝ 1 c ∧
      (∀ t ∈ Icc (0:ℝ) 1, c (1-t) = conj (c t)) ∧
      (∀ t ∈ Icc (0:ℝ) 1, t ≠ 1/4 → t ≠ 1-1/4 → cost g q (c t) < -(q:ℝ)*Real.log R) ∧
      ∃ k : ℝ, k ≠ 0 ∧ ∀ᶠ t in 𝓝 (1/4:ℝ), c t = saddleArc U (k*(t-1/4)) := by
  obtain ⟨f,hf,fx,fy,hs,k,hk,hp⟩ := h
  let c (t : ℝ) := f (2*t) + conj (f (2*(1-t))) - y
  have hc : ContDiff ℝ 1 c :=
    ((hf.comp (contDiff_const.mul contDiff_id)).add
      (Complex.conjCLE.contDiff.comp
        (hf.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))))).sub contDiff_const
  have hcy := Complex.conj_eq_iff_im.mpr hy
  have hs' (t : ℝ) : c (1-t) = conj (c t) := by
    simp only [c,sub_sub_cancel,map_sub,map_add,starRingEnd_self_apply,hcy,add_comm]
  have hl (t : ℝ) (ht : t ≤ 1/2) : c t = f (2*t) := by
    unfold c
    rw [fy (2*(1-t)) (by linarith),hcy,add_sub_cancel_right]
  have hr' (t : ℝ) (ht : 1/2 ≤ t) : c t = conj (f (2*(1-t))) := by
    rw [← hl (1-t) (by linarith),hs',starRingEnd_self_apply]
  have h0 : c 0 = x := by rw [hl 0 (by norm_num),fx _ (by norm_num)]
  have h1 : c (1/2) = y := by rw [hl _ le_rfl,fy _ (by norm_num)]
  have hmid : f (1/2) = z := by simpa [saddleArc,hU] using hp.self_of_nhds
  have hgood (s : ℝ) :
      ‖f s‖ ∈ Ioo (0:ℝ) 1 ∧ 0 ≤ (inverseMap g q (f s)).im := by
    by_cases he : s = 1/2
    · rw [he,hmid]
      exact ⟨hz,hu.le⟩
    exact ⟨(hs s he).1,(hs s he).2.1⟩
  have hd (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) : ‖c t‖ ∈ Ioo (0:ℝ) 1 := by
    rcases le_total t (1/2) with ht|ht
    · rw [hl t ht]
      exact (hgood _).1
    · rw [hr' t ht,Complex.norm_conj]
      exact (hgood _).1
  refine ⟨c,?_,hc,fun t _ => hs' t,?_,2*k,mul_ne_zero (by norm_num) hk,?_⟩
  · apply turn_from_inverse_image (q:=q) hg hr hc.continuous.continuousOn hd (fun t _ => hs' t)
    · rwa [h0]
    · intro t ht
      rw [hl t ht.2]
      exact (hgood _).2
    · rwa [h0]
    · rwa [h1]
  · intro t _ hq hq'
    rcases le_total t (1/2) with ht|ht
    · rw [hl t ht]
      exact (hs _ (by intro he; apply hq; linarith)).2.2
    · rw [hr' t ht]
      have hball : f (2*(1-t)) ∈ ball (0:ℂ) 1 :=
        mem_ball_zero_iff.mpr (hgood _).1.2
      rw [cost,hr _ hball,Complex.conj_re,Complex.norm_conj]
      exact (hs (2*(1-t)) (by intro he; apply hq'; linarith)).2.2
  · have ht : Tendsto (fun x : ℝ => 2*x) (𝓝 (1/4 : ℝ)) (𝓝 (1/2 : ℝ)) := by
      rw [show (1/2:ℝ) = 2 * (1/4) by norm_num]
      exact (continuous_const.mul continuous_id : Continuous (fun x : ℝ => 2*x)).tendsto (1/4)
    filter_upwards [ht.eventually hp,gt_mem_nhds (show (1/4:ℝ) < 1/2 by norm_num)] with t he ht'
    rw [hl t ht'.le,he]
    congr 1
    ring

end Hopkins
