import Hopkins.InverseCritical
import Hopkins.InverseSymmetry
import Hopkins.InverseRay
import Hopkins.RealPhase

/-!
# Exactly two critical preimages on the selected circle

Every selected preimage has the same height. When one of them is
nonreal and distinct heights are generic up to conjugation, the inverse
symmetry forces exactly one conjugate pair. Select the point with positive
imaginary part in the phase plane, without requiring its argument in the
image plane to be in the upper half-plane.
-/
namespace Hopkins
open Set Metric
open scoped ComplexConjugate

structure SelectedPair (g : ℂ → ℂ) (q : ℕ) (R : ℝ) (φ : ℂ → ℂ) (v : ℂ) : Prop where
  symm : ∀ y ∈ closedBall (0:ℂ) R, φ (conj y) = conj (φ y)
  positive : 0 < (φ v).im
  nonreal : v.im ≠ 0
  critical : deriv (inverseMap g q) (φ v) = 0
  only : ∀ y ∈ sphere (0:ℂ) R, deriv (inverseMap g q) (φ y) = 0 ↔ y = v ∨ y = conj v

variable {g ψ φ : ℂ → ℂ} {R : ℝ} {q : ℕ}

private theorem conj_sphere {w : ℂ} (hw : w ∈ sphere (0:ℂ) R) :
    conj w ∈ sphere (0:ℂ) R := by
  simpa only [mem_sphere,dist_zero_right,Complex.norm_conj] using hw

theorem lifted_cost (hR : 0 < R) (hq : 0 < q)
    (he : ∀ w ∈ closedBall (0:ℂ) R, inverseMap g q (φ w) = w)
    {w : ℂ} (hw : w ∈ sphere (0:ℂ) R) :
    cost g q (φ w) = -(q:ℝ) * Real.log R := by
  have hr : ‖w‖ = R := by simpa only [mem_sphere,dist_zero_right] using hw
  have hn : φ w ≠ 0 := by
    intro h
    have he' := he w (sphere_subset_closedBall hw)
    rw [h,inverseMap_zero] at he'
    rw [← he',norm_zero] at hr
    exact hR.ne hr
  rw [cost_inverseMap g hq hn,he _ (sphere_subset_closedBall hw),hr]

theorem selected_pair_of_symm (hR : 0 < R)
    (hg : AnalyticOnNhd ℂ g (ball 0 1)) (hq : 0 < q)
    (hs : ∀ z ∈ ball (0:ℂ) 1, g (conj z) = conj (g z))
    (hφ : ∀ y ∈ closedBall (0:ℂ) R, φ (conj y) = conj (φ y))
    (hm : MapsTo φ (closedBall 0 R) (ball 0 1))
    (he : ∀ w ∈ closedBall (0:ℂ) R, inverseMap g q (φ w) = w)
    (htie : ∀ z ∈ ball (0:ℂ) 1, ∀ u ∈ ball (0:ℂ) 1,
      z * deriv g z = (q:ℂ) → u * deriv g u = (q:ℂ) →
      cost g q z = cost g q u → u = z ∨ u = conj z)
    {w : ℂ} (hw : w ∈ sphere (0:ℂ) R) (hd : deriv (inverseMap g q) (φ w) = 0)
    (hn : (φ w).im ≠ 0) :
    ∃ v ∈ sphere (0:ℂ) R, 0 < (φ v).im ∧ (φ v = φ w ∨ φ v = conj (φ w)) ∧
      SelectedPair g q R φ v := by
  have hconj (u : ℂ) (hu : u ∈ sphere (0:ℂ) R)
      (h : deriv (inverseMap g q) (φ u) = 0) :
      deriv (inverseMap g q) (φ (conj u)) = 0 := by
    have hu' := sphere_subset_closedBall hu
    have hcrit := (inverseMap_deriv_zero_iff hg hq (hm hu')).mp h
    apply (inverseMap_deriv_zero_iff hg hq (hm (sphere_subset_closedBall (conj_sphere hu)))).mpr
    rw [hφ _ hu',deriv_conj hg hs (mem_ball_zero_iff.mp (hm hu')),← map_mul,hcrit,map_natCast]
  have hex : ∃ v ∈ sphere (0:ℂ) R, 0 < (φ v).im ∧ (φ v = φ w ∨ φ v = conj (φ w)) ∧
      deriv (inverseMap g q) (φ v) = 0 := by
    rcases lt_or_gt_of_ne hn with h | h
    · have hφw := hφ w (sphere_subset_closedBall hw)
      exact ⟨conj w,conj_sphere hw,by rw [hφw, Complex.conj_im]; exact neg_pos.mpr h,
        Or.inr hφw,hconj w hw hd⟩
    · exact ⟨w,hw,h,Or.inl rfl,hd⟩
  obtain ⟨v,hv,hp,heq,hreg⟩ := hex
  have hv' := sphere_subset_closedBall hv
  have hnon : v.im ≠ 0 := by
    intro hz
    have h := hφ _ hv'
    rw [Complex.conj_eq_iff_im.mpr hz] at h
    exact hp.ne (Complex.conj_eq_iff_im.mp h.symm).symm
  refine ⟨v,hv,hp,heq,⟨hφ,hp,hnon,hreg,?_⟩⟩
  intro y hy
  constructor
  · intro h
    have hy' := sphere_subset_closedBall hy
    have hcv := (inverseMap_deriv_zero_iff hg hq (hm hv')).mp hreg
    have hcy := (inverseMap_deriv_zero_iff hg hq (hm hy')).mp h
    have hsame := (lifted_cost hR hq he hv).trans (lifted_cost hR hq he hy).symm
    rcases htie _ (hm hv') _ (hm hy') hcv hcy hsame with h₁|h₂
    · exact Or.inl ((he _ hy').symm.trans ((congrArg _ h₁).trans (he _ hv')))
    · have h₁ := h₂.trans (hφ _ hv').symm
      exact Or.inr ((he _ hy').symm.trans ((congrArg _ h₁).trans
        (he _ (sphere_subset_closedBall (conj_sphere hv)))))
  · rintro (rfl|rfl)
    · exact hreg
    · exact hconj _ hv hreg

/-- For a nonreal selected critical point there is exactly one conjugate
pair, with a distinguished upper representative in the phase plane. -/
theorem DiskBranch.selected_pair (hp : DiskBranch (inverseMap g q) ψ R)
    (hg : AnalyticOnNhd ℂ g (ball 0 1)) (hq : 0 < q)
    (hs : ∀ z ∈ ball (0:ℂ) 1, g (conj z) = conj (g z))
    (hcont : ContinuousOn φ (closedBall 0 R))
    (heq : EqOn φ ψ (ball 0 R)) (hm : MapsTo φ (closedBall 0 R) (ball 0 1))
    (he : ∀ w ∈ closedBall (0:ℂ) R, inverseMap g q (φ w) = w)
    (htie : ∀ z ∈ ball (0:ℂ) 1, ∀ u ∈ ball (0:ℂ) 1,
      z * deriv g z = (q:ℂ) → u * deriv g u = (q:ℂ) →
      cost g q z = cost g q u → u = z ∨ u = conj z)
    {w : ℂ} (hw : w ∈ sphere (0:ℂ) R) (hd : deriv (inverseMap g q) (φ w) = 0)
    (hn : (φ w).im ≠ 0) :
    ∃ v ∈ sphere (0:ℂ) R, 0 < (φ v).im ∧ (φ v = φ w ∨ φ v = conj (φ w)) ∧
      SelectedPair g q R φ v :=
  selected_pair_of_symm hp.1 hg hq hs (hp.closed_conj hg hs hcont heq) hm he htie hw hd hn

end Hopkins
