import Hopkins.SelectedPair

/-!
# The upper selected saddle has an upper critical value

Follow the branch on the radius to the critical value. A nonreal
radius never has a real preimage by injectivity and conjugation. The
inverse equation identifies the sign near the origin.
-/
namespace Hopkins
open Set Metric Filter Topology
open scoped ComplexConjugate

theorem SelectedPair.upper {g ψ φ : ℂ → ℂ} {R : ℝ} {q : ℕ} {v : ℂ}
    (hg : AnalyticOnNhd ℂ g (ball 0 1)) (hg0 : g 0 = 0)
    (hp : DiskBranch (inverseMap g q) ψ R) (hcont : ContinuousOn φ (closedBall 0 R))
    (he : ∀ w ∈ closedBall (0:ℂ) R, inverseMap g q (φ w) = w)
    (hv : v ∈ sphere (0:ℂ) R) (h : SelectedPair g q R φ v) :
    0 < v.im := by
  have hR := hp.1
  have hv' : ‖v‖ = R := by simpa only [mem_sphere, dist_zero_right] using hv
  have hφ0 : φ 0 = 0 := (inverseMap_eq_zero_iff g q _).mp
    (he 0 (mem_closedBall_self hR.le))
  let p := fun t : ℝ => (t:ℂ)*v
  have hm : MapsTo p (Icc 0 1) (closedBall (0:ℂ) R) := by
    intro t ht
    rw [mem_closedBall_zero_iff,show p t = _ from rfl,norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht.1,hv']
    exact mul_le_of_le_one_left hR.le ht.2
  have hc : ContinuousOn (φ ∘ p) (Icc 0 1) :=
    hcont.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn hm
  have h0 : (φ ∘ p) 0 = 0 := by simp [p,hφ0]
  have h1 : (φ ∘ p) 1 = φ v := by simp [p]
  have hn {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) : ((φ ∘ p) t).im ≠ 0 := by
    intro hr
    have ht' := hm (show t ∈ Icc (0:ℝ) 1 from ⟨ht.1.le,ht.2⟩)
    have ht'' : conj (p t) ∈ closedBall (0:ℂ) R := by
      simpa only [mem_closedBall_zero_iff, Complex.norm_conj] using ht'
    have hsame : φ (conj (p t)) = φ (p t) :=
      (h.symm _ ht').trans (Complex.conj_eq_iff_im.mpr hr)
    have hreal : conj (p t) = p t :=
      (he _ ht'').symm.trans ((congrArg _ hsame).trans (he _ ht'))
    have him := Complex.conj_eq_iff_im.mp hreal
    rw [show p t = (t:ℂ)*v from rfl,Complex.im_ofReal_mul] at him
    exact mul_ne_zero ht.1.ne' h.nonreal him
  by_contra! hneg
  have hvneg : v.im < 0 := lt_of_le_of_ne hneg h.nonreal
  have tφ : Tendsto (φ ∘ p) (𝓝[>] 0) (𝓝 0) := by
    have hh := (hc _ (left_mem_Icc.mpr zero_le_one)).tendsto
    rw [h0] at hh
    exact hh.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT zero_lt_one))
  have hg' := (hg 0 (mem_ball_self zero_lt_one)).continuousAt.tendsto.comp tφ
  rw [hg0] at hg'
  have hlim : Tendsto (fun t => (v * Complex.exp (g ((φ ∘ p) t) / (q:ℂ))).im)
      (𝓝[>] 0) (𝓝 v.im) := by
    have hy := Complex.continuous_exp.continuousAt.tendsto.comp (hg'.div_const (q:ℂ))
    have hz := Complex.continuous_im.continuousAt.tendsto.comp (hy.const_mul v)
    simpa only [Function.comp_def,zero_div,Complex.exp_zero,mul_one] using hz
  obtain ⟨a,hlo,ha,ha'⟩ := ((hlim.eventually_lt_const hvneg).and
    ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)))).exists
  change a < 1 at ha'
  have hl : ((φ ∘ p) a).im < 0 := by
    have hh := he _ (hm (show a ∈ Icc (0:ℝ) 1 from ⟨ha.le,ha'.le⟩))
    rw [inverseMap, Complex.exp_neg,← div_eq_mul_inv,div_eq_iff (Complex.exp_ne_zero _)] at hh
    rw [Function.comp_apply,hh]
    change (((a:ℂ)*v) * Complex.exp (g (φ (p a)) / ↑q)).im < 0
    rw [mul_assoc,Complex.im_ofReal_mul]
    exact mul_neg_of_pos_of_neg ha hlo
  have hr : 0 < ((φ ∘ p) 1).im := h1.symm ▸ h.positive
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc ha'.le
    ((Complex.continuous_im.comp_continuousOn hc).mono (Icc_subset_Icc ha.le le_rfl))
    (show (0:ℝ) ∈ Icc ((φ ∘ p) a).im ((φ ∘ p) 1).im from ⟨hl.le,hr.le⟩)
  exact hn ⟨ha.trans_le ht.1,ht.2⟩ ht'

end Hopkins
