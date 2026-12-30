import Hopkins.MaximalBranch

/-!
# Conjugation symmetry of the maximal inverse and its boundary values

The reflected branch is holomorphic and is an inverse on the same disk.
Agreement on that disk extends to the boundary by continuity.
-/
namespace Hopkins
open Set Filter Topology Metric
open scoped ComplexConjugate

private theorem reflection_deriv {f : ℂ → ℂ} {z d : ℂ} (hf : HasDerivAt f d (conj z)) :
    HasDerivAt (fun w : ℂ => conj (f (conj w))) (conj d) z := by
  have ht : Tendsto (fun w : ℂ => conj w) (𝓝[≠] (0:ℂ)) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using ((Complex.continuous_conj.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ)))
    · filter_upwards [self_mem_nhdsWithin] with w hw
      change conj w ≠ 0
      intro h
      exact hw (show w = 0 by simpa using congrArg (fun v : ℂ => conj v) h)
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  simpa only [Function.comp_def,smul_eq_mul,map_add,map_mul,map_sub,map_inv₀,Complex.conj_conj]
    using (Complex.continuous_conj.tendsto _).comp (hf.tendsto_slope_zero.comp ht)

theorem inverseMap_conj {g : ℂ → ℂ} (hs : ∀ z ∈ ball (0:ℂ) 1, g (conj z) = conj (g z))
    (q : ℕ) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    inverseMap g q (conj z) = conj (inverseMap g q z) := by
  rw [inverseMap,inverseMap,hs z hz,map_mul,← Complex.exp_conj,map_neg,map_div₀,map_natCast]

private theorem conj_ball {R : ℝ} {w : ℂ} (h : w ∈ ball (0:ℂ) R) :
    conj w ∈ ball (0:ℂ) R := by
  rwa [mem_ball_zero_iff, Complex.norm_conj, ← mem_ball_zero_iff]

theorem DiskBranch.commutes_conj {g ψ : ℂ → ℂ} {R : ℝ} {q : ℕ}
    (hp : DiskBranch (inverseMap g q) ψ R) (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hs : ∀ z ∈ ball (0:ℂ) 1, g (conj z) = conj (g z)) :
    ∀ w ∈ ball (0:ℂ) R, ψ (conj w) = conj (ψ w) := by
  let χ := fun w : ℂ => conj (ψ (conj w))
  have hχ : DiskBranch (inverseMap g q) χ R := by
    refine ⟨hp.1,?_,?_,?_⟩
    · intro w hw
      exact (reflection_deriv (hp.2.1.differentiableAt
        (isOpen_ball.mem_nhds (conj_ball hw))).hasDerivAt).differentiableAt.differentiableWithinAt
    · intro w hw
      exact conj_ball (hp.2.2.1 (conj_ball hw))
    · intro w hw
      rw [show χ w = conj (ψ (conj w)) from rfl,inverseMap_conj hs q (hp.2.2.1 (conj_ball hw)),
        hp.2.2.2 _ (conj_ball hw),Complex.conj_conj]
  have h0 := mem_ball_self (x := (0:ℂ)) zero_lt_one
  have hn : deriv (inverseMap g q) 0 ≠ 0 := by
    simp [inverseMap_deriv hg q h0,Complex.exp_ne_zero]
  have hz (x : ℂ) : inverseMap g q x = 0 ↔ x = 0 := by
    simp [inverseMap,Complex.exp_ne_zero]
  intro w hw
  have he := diskBranch_agree (inverseMap_analytic hg q _ h0) hz hn hp hχ
    (show conj w ∈ ball (0:ℂ) R ∩ ball 0 R from ⟨conj_ball hw,conj_ball hw⟩)
  simpa only [χ, Complex.conj_conj] using he

theorem DiskBranch.closed_conj {g ψ φ : ℂ → ℂ} {R : ℝ} {q : ℕ}
    (hp : DiskBranch (inverseMap g q) ψ R) (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hs : ∀ z ∈ ball (0:ℂ) 1, g (conj z) = conj (g z))
    (hcont : ContinuousOn φ (closedBall 0 R)) (heq : EqOn φ ψ (ball 0 R)) :
    ∀ w ∈ closedBall (0:ℂ) R, φ (conj w) = conj (φ w) := by
  have h : EqOn (fun w => φ (conj w)) (fun w => conj (φ w)) (ball (0:ℂ) R) := by
    intro w hw
    exact (heq (conj_ball hw)).trans ((hp.commutes_conj hg hs _ hw).trans
      (congrArg (fun v : ℂ => conj v) (heq hw).symm))
  have hm : MapsTo (fun w : ℂ => conj w) (closedBall 0 R) (closedBall 0 R) := by
    intro w hw
    rwa [mem_closedBall_zero_iff, Complex.norm_conj, ← mem_closedBall_zero_iff]
  have hcl := closure_ball (0:ℂ) hp.1.ne'
  exact fun _ hw => h.of_subset_closure
    (hcont.comp Complex.continuous_conj.continuousOn hm)
    (Complex.continuous_conj.comp_continuousOn hcont) ball_subset_closedBall hcl.symm.subset hw

end Hopkins
