import Hopkins.Model

/-!
# Replacing a single coordinate

Replacing one input by a fresh independent uniform input preserves the model.
The proof computes the mass of every finite cylinder. Fubini then rules out
measurable events with countable sections in the resampled coordinate.
-/
noncomputable section
namespace Hopkins

open MeasureTheory Set Real

def resample (k : ℕ) (p : (ℕ → ℝ) × ℝ) := Function.update p.1 k p.2

theorem measurable_resample (k : ℕ) : Measurable (resample k) := by
  apply measurable_pi_lambda
  intro i
  by_cases hi : i = k
  · subst i
    simpa only [resample, Function.update_self] using
      (measurable_snd : Measurable (fun p : (ℕ → ℝ) × ℝ => p.2))
  · simpa only [resample, Function.update_of_ne hi] using
      ((measurable_pi_apply i).comp
        (measurable_fst : Measurable (fun p : (ℕ → ℝ) × ℝ => p.1)))

theorem resample_cylinder (k : ℕ) (s : Finset ℕ) (t : ℕ → Set ℝ) :
    resample k ⁻¹' (Set.pi (↑s) t) =
      (Set.pi (↑(s.erase k)) t) ×ˢ (if k ∈ s then t k else Set.univ) := by
  ext p
  simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe, Finset.mem_erase,
    resample]
  constructor
  · intro h
    constructor
    · intro i hi
      simpa only [Function.update_of_ne hi.1] using h i hi.2
    · split
      · next hk => simpa only [Function.update_self] using h k hk
      · exact mem_univ _
  · rintro ⟨h,hu⟩ i hi
    by_cases he : i = k
    · subst i
      rw [Function.update_self]
      rwa [if_pos hi] at hu
    · rw [Function.update_of_ne he]
      exact h i ⟨he,hi⟩

theorem resample_map (k : ℕ) :
    Measure.map (resample k) (model.prod uniform01) = model := by
  refine Measure.eq_infinitePi (fun _ : ℕ => uniform01) ?_
  intro s t ht
  have hs : MeasurableSet (Set.pi (↑s) t) :=
    MeasurableSet.pi (Finset.countable_toSet s) ht
  have he : ∀ i ∈ s.erase k, MeasurableSet (t i) := fun i hi =>
    ht i (Finset.mem_of_mem_erase hi)
  rw [Measure.map_apply (measurable_resample k) hs, resample_cylinder, Measure.prod_prod,
    model, Measure.infinitePi_pi _ he]
  by_cases hk : k ∈ s
  · rw [if_pos hk]
    exact Finset.prod_erase_mul s (fun i => uniform01 (t i)) hk
  · rw [if_neg hk, Finset.erase_eq_of_not_mem hk, measure_univ, mul_one]

theorem countable_exp_preimage {S : Set ℝ} (hs : S.Countable) :
    {u : ℝ | u ∈ Set.Ioc (0:ℝ) 1 ∧ expQuantile u ∈ S}.Countable := by
  apply Set.Countable.mono _ (hs.image (fun x => exp (-x)))
  rintro u ⟨hu,he⟩
  refine ⟨expQuantile u,he,?_⟩
  change 0 < u ∧ u ≤ 1 at hu
  simp only [expQuantile, if_pos hu, neg_neg, Real.exp_log hu.1]

theorem ae_of_resample_at (k : ℕ) {E : Set (ℕ → ℝ)} (hE : MeasurableSet E)
    (h : ∀ᵐ ω ∂model, {u : ℝ | u ∈ Ioc (0:ℝ) 1 ∧ Function.update ω k u ∈ E}.Countable) :
    ∀ᵐ ω ∂model, ω ∉ E := by
  have hp : MeasurableSet {ω | ω ∉ E} := hE.compl
  rw [← resample_map k]
  apply (ae_map_iff (measurable_resample k).aemeasurable hp).2
  apply (Measure.ae_prod_iff_ae_ae ((measurable_resample k) hp)).2
  filter_upwards [h] with ω hω
  change ∀ᵐ u ∂volume.restrict (Ioc (0:ℝ) 1), Function.update ω k u ∉ E
  apply (ae_restrict_iff' measurableSet_Ioc).2
  rw [ae_iff]
  simpa only [_root_.not_imp, not_not] using hω.measure_zero volume

theorem ae_of_swap [Palette] (k : ℕ) {E : Set (ℕ → ℝ)} (hE : MeasurableSet E)
    (h : ∀ᵐ ω ∂model, {u : ℝ | u ∈ Ioc (0:ℝ) 1 ∧ swapX ω k u ∈ E}.Countable) :
    ∀ᵐ ω ∂model, ω ∉ E :=
  ae_of_resample_at (pal*k) hE h

theorem countable_moved_preimage [Palette] (ω : ℕ → ℝ) (k : ℕ) {S : Set ℝ} (hs : S.Countable) :
    {u : ℝ | u ∈ Set.Ioc (0:ℝ) 1 ∧ movedX ω k u ∈ S}.Countable := by
  refine (countable_exp_preimage (hs.image
    fun x => (x - exponentialX ω k)*pal + baseX ω (pal*k))).mono ?_
  rintro u ⟨hu,he⟩
  refine ⟨hu,_,he,?_⟩
  have := pal_real.ne'
  rw [moved_eq]
  field_simp
  ring

end Hopkins
