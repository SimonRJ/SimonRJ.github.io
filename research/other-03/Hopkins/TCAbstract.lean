import Hopkins.CentralMargin

/-!
# From pointwise central control and two exterior bounds to the sign margin

The set G includes the central set S. Its remaining part allows the
absolute full integrand to be estimated by the core mass with a variable
weight. On the complement of G, possible zero traces are harmless
because the estimate refers directly to the full integrand.
-/
namespace Hopkins
open MeasureTheory

theorem tc_abstract {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {U V : Ω → ℂ}
    {S G : Set Ω} {e P : ℝ} {α : Ω → ℝ}
    (hu : Integrable U μ) (hv : Integrable V μ) (hs : MeasurableSet S)
    (hg : MeasurableSet G) (hsub : S ⊆ G) (hp : 0 < P)
    (hM : 0 < ∫ x in S, ‖U x‖ ∂μ)
    (hmain : (∫ x in S, ‖U x‖ ∂μ)/2 ≤ ∫ x in S, (U x).re ∂μ)
    (hα : IntegrableOn (fun x => α x * ‖U x‖) (G \ S) μ)
    (hc : ∀ x ∈ S, ‖V x - ((e*P:ℝ):ℂ)*U x‖ ≤ P/4*‖U x‖)
    (hm : ∀ x ∈ G \ S, ‖V x‖ ≤ P * α x * ‖U x‖)
    (hmid : (∫ x in G \ S, α x*‖U x‖ ∂μ) ≤ (∫ x in S, ‖U x‖ ∂μ)/16)
    (htail : (∫ x in Gᶜ, ‖V x‖ ∂μ) ≤ P*(∫ x in S, ‖U x‖ ∂μ)/16) :
    Margin μ U V S e P := by
  refine ⟨hs,hM,hmain,?_,?_⟩
  · have he : Integrable (fun x => ‖V x - ((e*P:ℝ):ℂ)*U x‖) μ :=
      (hv.sub (hu.const_mul _)).norm
    have h := setIntegral_mono_on he.integrableOn (hu.norm.const_mul (P/4)).integrableOn hs hc
    rw [integral_const_mul] at h
    exact h.trans_eq (by ring)
  · have had : Disjoint (G \ S) Gᶜ := Set.disjoint_iff.mpr fun x hx => hx.2 hx.1.1
    have heq : Sᶜ = (G \ S) ∪ Gᶜ := by
      ext x
      exact ⟨fun h => (em (x ∈ G)).elim (fun hx => Or.inl ⟨hx,h⟩) Or.inr,
        fun h => h.elim (fun hx => hx.2) (fun hx h => hx (hsub h))⟩
    have hα' : IntegrableOn (fun x => P * (α x * ‖U x‖)) (G \ S) μ :=
      Integrable.const_mul hα _
    have h := setIntegral_mono_on hv.norm.integrableOn hα' (hg.diff hs)
      (fun x hx => (hm x hx).trans_eq (mul_assoc _ _ _))
    rw [integral_const_mul] at h
    rw [heq,setIntegral_union had hg.compl hv.norm.integrableOn hv.norm.integrableOn]
    exact (add_le_add (h.trans (mul_le_mul_of_nonneg_left hmid hp.le)) htail).trans_eq (by ring)

end Hopkins
