import Hopkins.TCPatternLocal

/-!
# A single mass bound for each nonempty pattern

The label map determines the central region and the split into few and
many exceptions. A common majorant with the original high traces suffices
on the entire exterior. No integrability of a weighted core is assumed.
-/
noncomputable section
namespace Hopkins
open Filter Finset MeasureTheory OPAC038 UnitAddTorus
attribute [local instance] Real.fact_zero_lt_one
attribute [local instance] circleMeasure circleProb

private theorem tc_label_measurable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {p : Ω → ι} (hp : ∀ a, MeasurableSet {x | p x = a}) (V : ι → ℝ) :
    Measurable (fun x => V (p x)) := by
  classical
  have he : (fun x => V (p x)) =
      fun x => ∑ a, {x | p x = a}.indicator (fun _ => V a) x := by
    funext x
    rw [sum_eq_single (p x)]
    · simp
    · intro a _ h
      simp [Ne.symm h]
    · simp
  rw [he]
  exact Finset.measurable_sum _ (fun a _ => measurable_const.indicator (hp a))

private theorem tc_label_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U : Ω → ℂ} {r : ℕ} {p : Ω → Finset (Fin r)} {B : ℝ}
    (hp : ∀ a, MeasurableSet {x | p x = a}) (hU : Integrable U μ)
    (hB : 0 ≤ B) (η : ℝ) :
    Integrable (fun x => tcWeight B (η + 36*(p x).card) * ‖U x‖) μ := by
  apply hU.norm.bdd_mul (tc_label_measurable hp
    (fun a => tcWeight B (η + 36*a.card))).aestronglyMeasurable
  refine ⟨tcWeight B (η + 36*r), fun x => ?_⟩
  have hx : ((p x).card:ℝ) ≤ r := by exact_mod_cast (card_le_univ (p x)).trans_eq (Fintype.card_fin r)
  rw [tcWeight, tcWeight, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  gcongr

def PatternTest (A : Layout) (L n : ℕ) (f : ℕ → ℕ) (N m R ε η : ℝ) : Prop :=
  let r := A.H.length
  let μ := coreMeasure r
  let d := tailDegree A.first A.second L
  ∃ (Z : CoreTorus r → Fin r → ℂˣ) (J : CoreTorus r → ℂ)
    (p : CoreTorus r → Finset (Fin r)) (C : CoreTorus r → ℕ → ℝ),
    let E := fun a => {x | p x = a}
    let S := E ∅
    let U := fun x => J x * symCore A L n f (Z x)
    let M := ∫ x in S, ‖U x‖ ∂μ
    let T := fun x => ‖J x‖ * farSharp A L n f (C x) (Z x)
    CoreMoments μ Z J ∧ (∀ a, MeasurableSet (E a)) ∧
    0 < M ∧ M/2 ≤ (∫ x in S, (U x).re ∂μ) ∧
    (∀ x i, |‖(Z x i:ℂ)‖-1| ≤ ε) ∧
    (∀ x, ((p x).card:ℝ) ≤ m/10 →
      (∃ u : ℂ, ∃ δ : ℝ, ‖u‖ = 1 ∧ 0 ≤ δ ∧ δ ≤ ε ∧ 4*(r:ℝ)*δ^2 ≤ η ∧
        ∀ i, i ∉ p x → ‖(Z x i:ℂ)-u‖ ≤ δ) ∧
      (∀ k, 1 ≤ k → k ≤ n → f k ≠ 0 →
        N/2 ≤ ‖tracePower (Z x) k‖ + 3*(p x).card)) ∧
    (∀ x ∈ Sᶜ, ∀ k, 1 ≤ k → k ≤ d → 0 < omitOnes f d k → Real.exp (1/2) ≤ C x k) ∧
    IntegrableOn T Sᶜ μ ∧
    ∀ a : Finset (Fin r), a.Nonempty → (∫ x in E a, T x ∂μ) ≤ R*M*Real.exp (-m*a.card)

theorem PatternTest.core {A : Layout} {L n : ℕ} {f : ℕ → ℕ} {ε η B D m R N : ℝ}
    (h : PatternTest A L n f N m R ε η) (hL : 3 ≤ L) (hn : 0 < n)
    (hB : 0 ≤ B) (hR : 0 ≤ R) (hm : 0 ≤ m) (hN : 8 ≤ N) (hr : N ≤ A.H.length)
    (hε : 0 < ε) (he : ε ≤ 1/2) (hη : η ≤ ε) (hsmall : m ≤ ε*N/20)
    (hcost : PatternCosts A.H.length n (tailDegree A.first A.second L) m R B 36 D) :
    CoreTest A L n f ε η B D := by
  obtain ⟨Z, J, p, C, hz, hE, hM, hmain, hrad, hlocal, hC, hT, hpat⟩ := h
  let r := A.H.length
  let μ := coreMeasure r
  let U := fun x => J x * symCore A L n f (Z x)
  let T := fun x => ‖J x‖ * farSharp A L n f (C x) (Z x)
  let E := fun a => {x | p x = a}
  let S := E ∅
  let G := {x | ((p x).card:ℝ) ≤ m/10}
  let H := fun x => η + 36*(p x).card
  have hG : MeasurableSet G :=
    measurableSet_le (tc_label_measurable hE (fun a => (a.card:ℝ))) measurable_const
  have hsub : S ⊆ G := by
    intro x hx
    change p x = ∅ at hx
    simp [G, hx]
    positivity
  have hg : Gᶜ ⊆ Sᶜ := Set.compl_subset_compl.mpr hsub
  have ha (a : Finset (Fin r)) (ha : a.Nonempty) : E a ⊆ Sᶜ :=
    fun _ hx heq => ha.ne_empty (Eq.trans (Eq.symm hx) heq)
  have hU : Integrable U μ := symCore_integrable A L n hn f hz
  have hweight := (tc_label_integrable hE hU hB η).integrableOn (s := G \ S)
  refine CoreTest.of_patterns (Z := Z) (J := J) (S := S) (G := G) (H := H)
    (C := C) (E := E) hn hB hR hm hcost hz (hE ∅) hG hsub hM hmain ?_ ?_ hweight
      (fun x _ => (tc_pattern_moduli he (hrad x)).1)
      (fun x _ => (tc_pattern_moduli he (hrad x)).2)
      (fun x hx => hC x (hg hx)) (hT.mono_set hg) hE ?_ ?_ ?_
      (fun x _ => ⟨p x, rfl⟩) ?_ ?_
  · intro x hx
    obtain ⟨⟨u, δ, hu, hδ, hδ', hδr, hnear⟩, htrace⟩ := hlocal x hx
    exact tc_pattern_near hN hr hε he hη hsmall hx (hrad x) hu hδ hδ' hδr hnear htrace
  · intro x hx
    change p x = ∅ at hx
    simp [H, hx]
  · intro x hx
    exact ⟨p x, nonempty_iff_ne_empty.mpr hx.2, rfl⟩
  · intro a _ x hx
    have heq : p x = a := hx.2
    rw [show H x = η + 36*a.card by unfold H; rw [heq]]
    linarith only [hη, he]
  · intro a hne
    have hi : (∫ x in E a, ‖U x‖ ∂μ) ≤ ∫ x in E a, T x ∂μ := by
      apply setIntegral_mono_on hU.norm.integrableOn (hT.mono_set (ha a hne)) (hE a)
      intro x hx
      unfold U
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (tc_pattern_core_bound A L n f (C x) (Z x) hL (hC x (ha a hne hx))) (norm_nonneg _)
    apply le_trans _ (hi.trans (hpat a hne))
    exact setIntegral_mono_set hU.norm.integrableOn
      (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun _ => fun hx => hx.2)
  · rintro a ⟨x, hx, heq⟩
    change p x = a at heq
    change ¬ ((p x).card:ℝ) ≤ m/10 at hx
    rw [← heq]
    exact (lt_of_not_ge hx).le
  · rintro a ⟨x, hx, heq⟩
    change p x = a at heq
    change ¬ ((p x).card:ℝ) ≤ m/10 at hx
    have h' : m/10 < (a.card:ℝ) := heq ▸ lt_of_not_ge hx
    have hne : a.Nonempty := nonempty_iff_ne_empty.mpr (by
      intro hzero
      simp only [hzero, card_empty, Nat.cast_zero] at h'
      linarith)
    have heq' : Gᶜ ∩ E a = E a := Set.inter_eq_self_of_subset_right (by
      intro y hy
      change p y = a at hy
      change ¬ ((p y).card:ℝ) ≤ m/10
      rw [hy]
      exact not_le.mpr h')
    rw [heq']
    exact hpat a hne

end Hopkins
