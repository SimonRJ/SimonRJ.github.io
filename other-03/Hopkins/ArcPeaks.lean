import Hopkins.ArcData
import Hopkins.SaddlePrefactor

/-!
# The two regular peaks on the reflected traversal

The only local information needed about the joined path is that it
traverses a straight segment of the quadratic coordinate at nonzero
speed near the first saddle. Reflection supplies the other maximum.
-/
namespace Hopkins
open Metric Set Filter Topology
open scoped ComplexConjugate

variable {g X U : ℂ → ℂ} {z : ℂ} {q : ℕ} {D R k t A : ℝ} {c : ℝ → ℂ}

private theorem quad_negative {f : ℝ → ℝ} {Q : ℝ} (hQ : 0 < Q)
    (hf : ∀ᶠ x in 𝓝 t, f x = A - Q * (x-t)^2) :
    deriv (deriv f) t < 0 := by
  have he : f =ᶠ[𝓝 t] fun x => A - Q*(x-t)^2 := hf
  have h' : deriv (fun x => A - Q*(x-t)^2) = fun x => -(2*Q)*(x-t) := by
    funext x
    have hd := (((((hasDerivAt_id' x).sub_const t).pow 2).const_mul Q).const_sub A).deriv
    rw [hd]
    norm_num
    ring
  rw [he.deriv.deriv_eq,h',deriv_const_mul_field,deriv_sub_const,deriv_id'',mul_one]
  exact neg_neg_of_pos (by positivity)

private theorem arc_peak (hq : 0 < q) (h : SaddleData g q z X U D)
    (hk : k ≠ 0) (hl : ∀ᶠ s in 𝓝 t, c s = saddleArc U (k*(s-t))) :
    c t = z ∧ PeakAt c g q t ∧
      ∀ᶠ s in 𝓝 t, cost g q (c s) = cost g q z - ((q:ℝ)*k^2)*(s-t)^2 := by
  let u := fun s => k*(s-t)
  have hu : u t = 0 := by simp [u]
  have hc : c =ᶠ[𝓝 t] saddleArc U ∘ u := hl
  have hp := h.peak
  have he : c t = z := by
    rw [hc.eq_of_nhds,Function.comp_apply,hu,saddleArc,Complex.ofReal_zero,zero_mul,h.origin]
  have hm : ContDiffAt ℝ 2 u t := contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const)
  have hdiff : ContDiffAt ℝ 2 (saddleArc U) (u t) := hu.symm ▸ hp.1
  have hder : HasDerivAt u k t := by
    simpa only [mul_one] using (((hasDerivAt_id' t).sub_const t).const_mul k)
  have hn := (hp.1.differentiableAt (by norm_num)).hasDerivAt.scomp_of_eq t hder hu.symm
  have hc' : ∀ᶠ s in 𝓝 t, cost g q (c s) = cost g q z - ((q:ℝ)*k^2)*(s-t)^2 := by
    have hlt : Tendsto u (𝓝 t) (𝓝 0) := hu ▸ hm.continuousAt.tendsto
    filter_upwards [hc,hlt.eventually (ball_mem_nhds _ h.radius)] with s hs hsmall
    have hv : |u s| < D := by simpa [mem_ball,Real.dist_eq] using hsmall
    rw [hs,Function.comp_apply,h.vertical _ hv]
    unfold u
    ring
  refine ⟨he,⟨(hdiff.comp t hm).congr_of_eventuallyEq hc,?_,?_,
    quad_negative (by positivity : 0 < (q:ℝ)*k^2) hc'⟩,hc'⟩
  · rw [hc.deriv_eq,hn.deriv]
    exact smul_ne_zero hk hp.2.1
  · have hs := hp.2.2.1
    simpa only [he,saddleArc,Complex.ofReal_zero,zero_mul,h.origin] using hs

private theorem reflected_peak (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hs : ∀ z ∈ ball (0:ℂ) 1, g (conj z) = conj (g z))
    (ht : t ∈ Ioo (0:ℝ) 1) (hc : OneTurn c)
    (hr : ∀ s ∈ Icc (0:ℝ) 1, c (1-s) = conj (c s))
    (hp : PeakAt c g q t) {Q : ℝ} (hQ : 0 < Q)
    (hl : ∀ᶠ s in 𝓝 t, cost g q (c s) = A - Q*(s-t)^2) :
    PeakAt c g q (1-t) ∧ cost g q (c (1-t)) = cost g q (c t) := by
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
  have htc := (hc.disk t ht').2
  have hconj : ∀ s ∈ Icc (0:ℝ) 1, cost g q (c (1-s)) = cost g q (c s) := by
    intro s hu
    rw [hr s hu,cost,cost,hs _ (mem_ball_zero_iff.mpr (hc.disk s hu).2),
      Complex.norm_conj, Complex.conj_re]
  let j := fun s : ℝ => 1-s
  have hj : j (1-t) = t := by simp [j]
  have hd : HasDerivAt j (-1) (1-t) := (hasDerivAt_id' _).const_sub 1
  have hm : Tendsto j (𝓝 (1-t)) (𝓝 t) := by
    simpa only [hj] using hd.continuousAt.tendsto
  have hi : ∀ᶠ s in 𝓝 (1-t), j s ∈ Icc (0:ℝ) 1 := hm.eventually (Icc_mem_nhds ht.1 ht.2)
  have he : c =ᶠ[𝓝 (1-t)] Complex.conjCLE ∘ c ∘ j := by
    filter_upwards [hi] with s hu
    simpa only [j,sub_sub_cancel,Function.comp_apply,Complex.conjCLE_apply] using hr (j s) hu
  have hd₁ := (hp.1.differentiableAt (by norm_num)).hasDerivAt.scomp_of_eq (1-t) hd hj.symm
  have hd₂ := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (1-t) hd₁
  refine ⟨⟨?_,?_,?_,?_⟩,hconj t ht'⟩
  · have hdj : ContDiffAt ℝ 2 j (1-t) := contDiffAt_const.sub contDiffAt_id
    have hdc : ContDiffAt ℝ 2 c (j (1-t)) := by rw [hj]; exact hp.1
    exact (Complex.conjCLE.contDiff.contDiffAt.comp (1-t) (hdc.comp (1-t) hdj)).congr_of_eventuallyEq he
  · rw [he.deriv_eq]
    change deriv (Complex.conjCLE.toContinuousLinearMap ∘ (c ∘ j)) (1-t) ≠ 0
    rw [hd₂.deriv]
    exact Complex.conjCLE.map_ne_zero_iff.mpr (smul_ne_zero (by norm_num) hp.2.1)
  · rw [hr t ht',deriv_conj hg hs htc,← map_mul,hp.2.2.1,Complex.conj_ofReal]
  · refine quad_negative (A := A) hQ ?_
    filter_upwards [hi,hm.eventually hl] with s hu hs'
    have h := hconj (j s) hu
    rw [show 1-j s = s by simp [j]] at h
    rw [h,hs']
    unfold j
    ring

theorem witness_from_double_arc (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hs : ∀ z ∈ ball (0:ℂ) 1, g (conj z) = conj (g z))
    (hq : 0 < q) (h : SaddleData g q z X U D) (hz : 0 < z.im)
    (hh : cost g q z = -(q:ℝ)*Real.log R)
    (hc : OneTurn c) (hd : ContDiff ℝ 1 c)
    (hr : ∀ s ∈ Icc (0:ℝ) 1, c (1-s) = conj (c s))
    (hgap : ∀ t ∈ Icc (0:ℝ) 1, t ≠ 1/4 → t ≠ 1-1/4 → cost g q (c t) < -(q:ℝ)*Real.log R)
    (hk : k ≠ 0) (hl : ∀ᶠ s in 𝓝 (1/4:ℝ), c s = saddleArc U (k*(s-1/4))) :
    PeakWitness g q (z.re / ‖z‖) z := by
  obtain ⟨he,hp,hcost⟩ := arc_peak hq h hk hl
  have ht : (1/4:ℝ) ∈ Ioo (0:ℝ) 1 := by norm_num
  obtain ⟨hp',hcost'⟩ := reflected_peak hg hs ht hc hr hp (by positivity : 0 < (q:ℝ)*k^2) hcost
  exact ⟨c,hc,hd.contDiffOn,hr,1/4,ht,he,hz,rfl,hp,hp',by rwa [he] at hcost',
    fun t ht h₁ h₂ => (hgap t ht h₁ h₂).trans_eq hh.symm⟩
end Hopkins
