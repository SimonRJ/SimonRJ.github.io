import Hopkins.TCPatternLimit
import Hopkins.TCCore

/-!
# Pattern estimates imply the two exterior clauses of CoreTest

A fixed positive multiplier R in each mass bound can absorb several
regions for the same exceptional set. The smallness of the two costs
is uniform in the omitted degree as long as it is at most linear in rank.
-/
noncomputable section
namespace Hopkins
open Filter Finset MeasureTheory OPAC038 UnitAddTorus
attribute [local instance] Real.fact_zero_lt_one
attribute [local instance] circleMeasure circleProb

def PatternCosts (r n d : ℕ) (m R B Q D : ℝ) : Prop :=
  R * patternCost r m (Real.exp (B * (1+Q))) (B*Q) ≤ 1/16 ∧
  R * (farFactor r n d * farPatternCost r m) ≤ Real.exp (-D*r)/16

theorem tc_pattern_costs_eventually {ι : Type*} {l : Filter ι}
    {r n : ι → ℕ} {m : ι → ℝ} {R : ℝ}
    (hr : Tendsto r l atTop) (hn : Tendsto n l atTop)
    (hm : Tendsto (fun i => m i / Real.log (r i)) l atTop)
    (hm' : Tendsto (fun i => (m i)^2 / ((r i : ℝ) * Real.log (n i))) l atTop)
    (hR : 0 ≤ R) (B Q D c : ℝ) :
    ∀ᶠ i in l, r i ≤ n i → ∀ d : ℕ, (d:ℝ) ≤ c*r i →
      PatternCosts (r i) (n i) d (m i) R B Q D := by
  have ht := (patternCost_tendsto hr hm (Real.exp (B * (1+Q))) (B*Q)).const_mul R
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/16)),
    farPatternCost_small hr hn hm' (52+3*c) (D+R),
    hn.eventually (eventually_ge_atTop 10), hr.eventually (eventually_ge_atTop 1)]
    with i hmid hfar hni hri
  intro hrn d hd
  refine ⟨hmid, ?_⟩
  have hp : 0 ≤ farPatternCost (r i) (m i) := by unfold farPatternCost; positivity
  have h₁ := mul_le_mul_of_nonneg_right (farFactor_bound hni hri hrn hd) hp
  have h₂ : R ≤ Real.exp (R * r i) :=
    (le_mul_of_one_le_right hR (Nat.one_le_cast.mpr hri)).trans
      (by linarith only [Real.add_one_le_exp (R * r i)])
  refine (mul_le_mul_of_nonneg_left (h₁.trans hfar) hR).trans ?_
  apply (mul_le_mul_of_nonneg_right h₂ (by positivity :
    0 ≤ Real.exp (-(D+R) * r i) / 16)).trans_eq
  rw [← mul_div_assoc, ← Real.exp_add, show R*r i + -(D+R)*r i = -D*r i by ring]

theorem tc_pattern_weight {B H Q : ℝ} {k : ℕ} (hB : 0 ≤ B)
    (hH : H ≤ Q * (1+k)) :
    tcWeight B H ≤ Real.exp (B * (1+Q)) * Real.exp (B*Q*k) := by
  rw [tcWeight, ← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hH hB]

theorem tc_pattern_major_nonneg (A : Layout) (L n : ℕ) (f : ℕ → ℕ) (C : ℕ → ℝ)
    (z : Fin A.H.length → ℂˣ)
    (hC : ∀ k, 1 ≤ k → k ≤ n → 0 < omitOnes f (tailDegree A.first A.second L) k →
      Real.exp (1/2) ≤ C k) :
    0 ≤ farMajor A L n f C z := by
  apply mul_nonneg (norm_nonneg _) (prod_nonneg _)
  intro k hk
  by_cases h : omitOnes f (tailDegree A.first A.second L) (k+1) = 0
  · simp [h, lowMajorant]
  have hc := (Real.exp_pos _).trans_le (hC (k+1) (by omega) (mem_range.mp hk)
    (Nat.pos_of_ne_zero h))
  unfold lowMajorant
  positivity

theorem tc_pattern_sharp_nonneg (A : Layout) (L n : ℕ) (f : ℕ → ℕ) (C : ℕ → ℝ)
    (z : Fin A.H.length → ℂˣ)
    (hC : ∀ k, 1 ≤ k → k ≤ tailDegree A.first A.second L →
      0 < omitOnes f (tailDegree A.first A.second L) k → Real.exp (1/2) ≤ C k) :
    0 ≤ farSharp A L n f C z := by
  unfold farSharp
  refine mul_nonneg (tc_pattern_major_nonneg _ _ _ _ _ _ ?_) (norm_nonneg _)
  intro k hk _ hpos
  by_cases hd : k ≤ tailDegree A.first A.second L
  · apply hC k hk hd
    simpa only [omitOnes, lowProfile, if_pos hd] using hpos
  · simp [omitOnes, lowProfile, hd] at hpos

theorem CoreTest.of_patterns {A : Layout} {L n : ℕ} {f : ℕ → ℕ} {ε η B D m R Q : ℝ}
    (hn : 0 < n) (hB : 0 ≤ B) (hR : 0 ≤ R) (hm : 0 ≤ m)
    (hcost : PatternCosts A.H.length n (tailDegree A.first A.second L) m R B Q D)
    {Z : CoreTorus A.H.length → Fin A.H.length → ℂˣ} {J : CoreTorus A.H.length → ℂ}
    {S G : Set (CoreTorus A.H.length)} {H : CoreTorus A.H.length → ℝ}
    {C : CoreTorus A.H.length → ℕ → ℝ}
    {E : Finset (Fin A.H.length) → Set (CoreTorus A.H.length)} :
    let r := A.H.length
    let μ := coreMeasure r
    let d := tailDegree A.first A.second L
    let U := fun x => J x * symCore A L n f (Z x)
    let M := ∫ x in S, ‖U x‖ ∂μ
    let T := fun x => ‖J x‖ * farSharp A L n f (C x) (Z x)
    CoreMoments μ Z J → MeasurableSet S → MeasurableSet G → S ⊆ G →
    0 < M → M/2 ≤ (∫ x in S, (U x).re ∂μ) →
    (∀ x ∈ G, NearCore n f ε (H x) (Z x)) → (∀ x ∈ S, H x ≤ η) →
    IntegrableOn (fun x => tcWeight B (H x) * ‖U x‖) (G \ S) μ →
    (∀ x ∈ Gᶜ, ∀ i, ‖(Z x i:ℂ)⁻¹‖ ≤ 2) →
    (∀ x ∈ Gᶜ, ‖tracePower (Z x) 1‖ ≤ 2*(r:ℝ)) →
    (∀ x ∈ Gᶜ, ∀ k, 1 ≤ k → k ≤ d → 0 < omitOnes f d k → Real.exp (1/2) ≤ C x k) →
    IntegrableOn T Gᶜ μ →
    (∀ p, MeasurableSet (E p)) →
    (∀ x ∈ G \ S, ∃ p : Finset (Fin r), p.Nonempty ∧ x ∈ E p) →
    (∀ p : Finset (Fin r), p.Nonempty → ∀ x ∈ (G \ S) ∩ E p, H x ≤ Q * (1+p.card)) →
    (∀ p : Finset (Fin r), p.Nonempty →
      (∫ x in (G \ S) ∩ E p, ‖U x‖ ∂μ) ≤ R*M*Real.exp (-m*p.card)) →
    (∀ x ∈ Gᶜ, ∃ p, x ∈ E p) →
    (∀ p, (Gᶜ ∩ E p).Nonempty → m/10 ≤ p.card) →
    (∀ p, (Gᶜ ∩ E p).Nonempty →
      (∫ x in Gᶜ ∩ E p, T x ∂μ) ≤ R*M*Real.exp (-m*p.card)) →
    CoreTest A L n f ε η B D := by
  intro r μ d U M T hz hS hG hsub hM hmain hgood hcenter hα hi h₁ hC hint hE
    hmc hw hmb hfc hc hfb
  refine ⟨Z, J, S, G, H, C, hz, hS, hG, hsub, hM, hmain, hgood, hcenter, hα,
    ?_, hi, h₁, hC, hint, ?_⟩
  · have hu : Integrable U μ := symCore_integrable A L n hn f hz
    have ht := tc_pattern_middle (F := fun x => ‖U x‖) (α := fun x => tcWeight B (H x))
      (mul_nonneg hR hM.le) (Real.exp_pos _).le (hG.diff hS) hE hmc hu.norm.integrableOn
      (fun _ _ => norm_nonneg _) hα (fun p hp x hx => tc_pattern_weight hB (hw p hp x hx)) hmb
    refine ht.trans ?_
    exact (show R * M * patternCost r m (Real.exp (B*(1+Q))) (B*Q) =
      M * (R * patternCost r m (Real.exp (B*(1+Q))) (B*Q)) by ring).trans_le
      ((mul_le_mul_of_nonneg_left hcost.1 hM.le).trans_eq (by ring))
  · have ht := tc_pattern_far_of_count (F := T) (mul_nonneg hR hM.le) hm hG.compl hE hfc
      hint (fun x hx => mul_nonneg (norm_nonneg _)
        (tc_pattern_sharp_nonneg A L n f (C x) (Z x) (hC x hx))) hc hfb
    have hp : 0 ≤ farFactor r n d := by unfold farFactor; positivity
    refine (mul_le_mul_of_nonneg_left ht hp).trans ?_
    exact (show farFactor r n d * (R * M * farPatternCost r m) =
      M * (R * (farFactor r n d * farPatternCost r m)) by ring).trans_le
      ((mul_le_mul_of_nonneg_left hcost.2 hM.le).trans_eq (by ring))

end Hopkins
