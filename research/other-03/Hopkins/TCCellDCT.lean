import Hopkins.TCCellEstimates
import Hopkins.TCBoxRescale

/-!
# Dominated convergence and the assembly of all peak cells

The integration sets depend on rank. Extending each density by zero
allows ordinary dominated convergence on the fixed real vector space.
-/

noncomputable section
namespace Hopkins
open Filter Topology Set MeasureTheory OPAC038 OPAC038.Singletons

variable {x : ℕ → ℝ} {m : ℕ → ℕ} {f : ℕ → ℕ → ℕ} {q L j : ℕ}
  {u v : ℝ} {a b : ℂ} {z w : ℕ → ℂ} {d : ℝ} {t s ε : ℝ}
  {V : Fin 8 → ℝ} {p : Finset ℕ × Finset ℕ}

namespace MovingSignData
variable [Palette]
variable (h : MovingSignData x q L j u v m f a b z w d)

def cellExtension (t s ε : ℝ) (p : Finset ℕ × Finset ℕ) (V : Fin 8 → ℝ) (i : ℕ) :=
  (tcLocalBox ε V (paperRank q L j (m i))).indicator (h.rescaled t s p V i)

theorem cellExtension_integrable (he : TCSeparated t s ε) (p : Finset ℕ × Finset ℕ)
    (hV : ∀ k, 0 < V k) {i : ℕ} (hr : 0 < (paperRank q L j (m i):ℝ))
    (hi : Integrable (h.integrand i) (cubeMeasure 7)) :
    Integrable (h.cellExtension t s ε p V i) := by
  apply (integrable_indicator_iff (tcLocalBox_measurable _ _ _)).mpr
  exact Integrable.div_const (tc_cell_integrable he p hV hr hi) _

theorem cellExtension_integral (he : TCSeparated t s ε) (p : Finset ℕ × Finset ℕ)
    (hV : ∀ k, 0 < V k) {i : ℕ} (hr : 0 < (paperRank q L j (m i):ℝ)) :
    (∫ y, h.cellExtension t s ε p V i y) =
      (∫ y in tcCell t s ε p, h.integrand i y ∂cubeMeasure 7) / (h.scale i:ℂ) := by
  rw [cellExtension, integral_indicator (tcLocalBox_measurable _ _ _),
    tc_cell_rescale he p hV hr, Complex.real_smul, Complex.ofReal_inv]
  simp only [rescaled,integral_div,Complex.ofReal_mul]
  ring

theorem cellExtension_norm (he : TCSeparated t s ε) (p : Finset ℕ × Finset ℕ)
    (hV : ∀ k, 0 < V k) {i : ℕ} (hr : 0 < (paperRank q L j (m i):ℝ))
    (hS : 0 < h.scale i) :
    (∫ y, ‖h.cellExtension t s ε p V i y‖) =
      (∫ y in tcCell t s ε p, ‖h.integrand i y‖ ∂cubeMeasure 7) / h.scale i := by
  have hpos : 0 ≤ (∏ k, V k)*(paperRank q L j (m i):ℝ)^4*h.scale i :=
    (mul_pos (mul_pos (Finset.prod_pos fun k _ => hV k) (pow_pos hr _)) hS).le
  simp only [cellExtension,norm_indicator_eq_indicator_norm]
  rw [integral_indicator (tcLocalBox_measurable _ _ _), tc_cell_rescale he p hV hr,smul_eq_mul]
  simp only [rescaled,norm_div,Complex.norm_real,Real.norm_of_nonneg hpos,integral_div]
  ring

theorem cellExtension_bound (hb : h.CellBound t s ε p V) :
    ∃ B : (Fin 8 → ℝ) → ℝ, Integrable B ∧
      ∀ᶠ i in atTop, ∀ y, ‖h.cellExtension t s ε p V i y‖ ≤ B y := by
  obtain ⟨B,hB,hb'⟩ := hb
  refine ⟨fun y => ‖B y‖,hB.norm,?_⟩
  filter_upwards [hb'] with i hi y
  by_cases hy : y ∈ tcLocalBox ε V (paperRank q L j (m i))
  · rw [cellExtension,Set.indicator_of_mem hy]
    exact (hi y hy).trans (le_abs_self _)
  rw [cellExtension,Set.indicator_of_not_mem hy,norm_zero]
  exact norm_nonneg _

theorem cell_integral_limit (he : TCSeparated t s ε) (hV : ∀ k, 0 < V k)
    (hr : Tendsto (fun i => (paperRank q L j (m i):ℝ)) atTop atTop)
    (hi : ∀ᶠ i in atTop, Integrable (h.integrand i) (cubeMeasure 7))
    (hb : h.CellBound t s ε p V) {g : (Fin 8 → ℝ) → ℂ} (hg : h.CellLimit t s p V g) :
    Tendsto (fun i => (∫ y in tcCell t s ε p, h.integrand i y ∂cubeMeasure 7) /
      (h.scale i:ℂ)) atTop (𝓝 (∫ y, g y)) := by
  obtain ⟨B,hB,hb'⟩ := h.cellExtension_bound hb
  have hr' := hr.eventually (eventually_gt_atTop 0)
  have hd : Tendsto (fun i => ∫ y, h.cellExtension t s ε p V i y) atTop (𝓝 (∫ y, g y)) := by
    apply tendsto_integral_filter_of_dominated_convergence B _ _ hB
    · refine Eventually.of_forall fun y => (hg y).congr' ?_
      filter_upwards [tcLocalBox_eventually he.pos V hr y] with i hy
      exact (Set.indicator_of_mem hy _).symm
    · filter_upwards [hr',hi] with i hri hii
      exact (h.cellExtension_integrable he p hV hri hii).aestronglyMeasurable
    · exact hb'.mono (fun _ hi' => Eventually.of_forall hi')
  exact hd.congr' (hr'.mono fun _ hri => h.cellExtension_integral he p hV hri)

theorem cell_norm_bound (he : TCSeparated t s ε) (hV : ∀ k, 0 < V k)
    (hr : Tendsto (fun i => (paperRank q L j (m i):ℝ)) atTop atTop)
    (hi : ∀ᶠ i in atTop, Integrable (h.integrand i) (cubeMeasure 7))
    (hb : h.CellBound t s ε p V) :
    ∃ B : ℝ, ∀ᶠ i in atTop,
      (∫ y in tcCell t s ε p, ‖h.integrand i y‖ ∂cubeMeasure 7) / h.scale i ≤ B := by
  obtain ⟨B,hB,hb'⟩ := h.cellExtension_bound hb
  refine ⟨∫ y, B y,?_⟩
  filter_upwards [hr.eventually (eventually_gt_atTop 0),hi,hb'] with i hri hii hbi
  have hS : 0 < h.scale i := leadingScale_pos (Nat.cast_pos.mp hri) _ _ _
  rw [← h.cellExtension_norm he p hV hri hS]
  exact integral_mono (h.cellExtension_integrable he p hV hri hii).norm hB hbi

end MovingSignData

theorem local_estimate_of_cells [Palette] (hcell : CellEstimates) : LocalTailEstimate := by
  intro q hq L hL j hj x u v m hm f hf hl a b z w d h t s ρ R D δ
    ht hs ht' hs' ha hb hρ hρ' hR hD hδ hc
  obtain ⟨ε,V,p₀,g,he,hV,hp₀,_,hg,hg',hp⟩ := hcell q hq L hL j hj x u v m hm f hf hl
    a b z w d h t s ρ R D δ ht hs ht' hs' ha hb hρ hρ' hR hD hδ hc
  have hr : Tendsto (fun i => (paperRank q L j (m i):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((paper_layout_rank_grows q hq L hL j hj).comp hm.tendsto_atTop)
  have hi := (h.regular_integrals hq hL hj hm hf hc).mono fun _ hi' => hi'.2.2
  obtain ⟨B,hB⟩ := tc_cell_sum_norm (S := h.scale) he hi
    (fun p hp' => h.cell_norm_bound he hV hr hi (hp p hp').1)
  refine ⟨ε,B,he.pos,tc_cell_sum he hi ?_ ?_,hB⟩
  · have hcanonical := h.cell_integral_limit he hV hr hi (hp p₀ hp₀).1 hg
    rw [hg'] at hcanonical
    intro p hp' hbal
    apply hcanonical.congr'
    filter_upwards [(hp p hp').2.2 hbal] with i hpi
    rw [hpi]
  · intro p hp' hunbal
    have hu := h.cell_integral_limit he hV hr hi (hp p hp').1 ((hp p hp').2.1 hunbal)
    simpa only [Pi.zero_apply, integral_zero] using hu

theorem tail_estimate_of_cells [Palette] (hcell : CellEstimates) : TailEstimate :=
  tail_estimate_of_local (local_estimate_of_cells hcell)

end Hopkins
