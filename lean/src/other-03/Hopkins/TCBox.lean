import Hopkins.TCBoxDefs

/-!
# Decomposition of the peak set into disjoint open boxes

Use the actual occupation sets as the index of the partition. Separation
from the endpoints ensures that the ambient cube measure agrees with
Lebesgue measure on each of the resulting boxes.
-/
noncomputable section
namespace Hopkins
open Set Finset MeasureTheory

variable {t s ε r : ℝ} {p q : Finset ℕ × Finset ℕ} {v : Fin 8 → ℝ} {x : Fin 8 → ℝ}

theorem TCSeparated.not_both (h : TCSeparated t s ε) (i : Fin 8) (y : ℝ)
    (h₁ : |y - tcPick t s i| < ε) (h₂ : |y - (1-tcPick t s i)| < ε) : False := by
  have hu := (h.gap i).trans (abs_sub_le _ y _)
  rw [abs_sub_comm _ y] at hu
  linarith only [hu,h₁,h₂]

theorem TCSeparated.upper_iff (h : TCSeparated t s ε) (hx : x ∈ tcCell t s ε p)
    (i : Fin 8) : tcUpper p i ↔ |x i - tcPick t s i| < ε := by
  have hi := hx i
  by_cases hu : tcUpper p i
  · rw [tcCenter,if_pos hu] at hi
    exact iff_of_true hu hi
  · rw [tcCenter,if_neg hu] at hi
    exact iff_of_false hu (fun he => h.not_both i _ he hi)

theorem TCSeparated.dist (h : TCSeparated t s ε) (hx : x ∈ tcCell t s ε p) :
    tcBoxDist t s x = ∑ i, (x i - tcCenter t s p i)^2 := by
  apply sum_congr rfl
  intro i _
  have hi := hx i
  unfold tcPeakSq
  by_cases hu : tcUpper p i
  · rw [tcCenter,if_pos hu] at hi ⊢
    apply min_eq_left
    have ho := le_of_not_gt (h.not_both i _ hi)
    exact (sq_le_sq.mpr (hi.le.trans ho))
  · rw [tcCenter,if_neg hu] at hi ⊢
    apply min_eq_right
    exact sq_le_sq.mpr (hi.le.trans (le_of_not_gt (mt (h.upper_iff hx i).mpr hu)))

theorem TCSeparated.dist_local (h : TCSeparated t s ε) (p : Finset ℕ × Finset ℕ)
    (hx : x ∈ tcLocalBox ε v r) :
    tcBoxDist t s (tcLocalPoint t s p v r x) = ∑ i, (x i / v i / Real.sqrt r)^2 := by
  rw [h.dist (tcLocalPoint_mem t s p hx)]
  simp only [tcLocalPoint,add_sub_cancel_left]

theorem tcUpper_ext (hp : p ∈ twoSixAssignments) (hq : q ∈ twoSixAssignments)
    (he : ∀ i, tcUpper p i ↔ tcUpper q i) : p = q := by
  obtain ⟨hp₁,hp₂⟩ := mem_product.mp hp
  obtain ⟨hq₁,hq₂⟩ := mem_product.mp hq
  apply Prod.ext
  · ext j
    by_cases hj : j < 2
    · simpa [tcUpper,hj] using he ⟨j,by omega⟩
    · exact iff_of_false (fun h => hj (mem_range.mp (mem_powerset.mp hp₁ h)))
        (fun h => hj (mem_range.mp (mem_powerset.mp hq₁ h)))
  · ext j
    by_cases hj : j < 6
    · simpa [tcUpper] using he ⟨j+2,by omega⟩
    · exact iff_of_false (fun h => hj (mem_range.mp (mem_powerset.mp hp₂ h)))
        (fun h => hj (mem_range.mp (mem_powerset.mp hq₂ h)))

theorem TCSeparated.disjoint (h : TCSeparated t s ε)
    (hp : p ∈ twoSixAssignments) (hq : q ∈ twoSixAssignments) (hne : p ≠ q) :
    Disjoint (tcCell t s ε p) (tcCell t s ε q) := by
  exact Set.disjoint_left.mpr fun _ h₁ h₂ => hne
    (tcUpper_ext hp hq fun i => (h.upper_iff h₁ i).trans (h.upper_iff h₂ i).symm)

private theorem tcUpper_exists (P : Fin 8 → Prop) :
    ∃ p ∈ twoSixAssignments, ∀ i, tcUpper p i ↔ P i := by
  classical
  let p₁ := (range 2).filter fun i => ∃ h : i < 8, P ⟨i,h⟩
  let p₂ := (range 6).filter fun i => ∃ h : i+2 < 8, P ⟨i+2,h⟩
  refine ⟨(p₁,p₂),mem_product.mpr ⟨mem_powerset.mpr (filter_subset _ _),
    mem_powerset.mpr (filter_subset _ _)⟩,?_⟩
  rintro ⟨i,hi⟩
  by_cases h : i < 2
  · simp [tcUpper,h,p₁,hi]
  · simp [tcUpper,h,p₂,Nat.sub_add_cancel (not_lt.mp h),hi,show i-2 < 6 by omega]

theorem tcBox_union (t s : ℝ) (hε : 0 < ε) :
    tcBox t s ε = ⋃ p ∈ twoSixAssignments, tcCell t s ε p := by
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · intro hx
    obtain ⟨p,hp,he⟩ := tcUpper_exists fun i => |x i - tcPick t s i| < ε
    refine ⟨p,hp,?_⟩
    intro i
    have hh := hx i
    rw [tcPeakSq,min_lt_iff,sq_lt_sq,sq_lt_sq,abs_of_pos hε] at hh
    rw [tcCenter,if_congr (he i) rfl rfl]
    split
    · assumption
    · exact hh.resolve_left (by assumption)
  · rintro ⟨p,_,hp⟩ i
    rw [tcPeakSq,min_lt_iff,sq_lt_sq,sq_lt_sq,abs_of_pos hε]
    have hi := hp i
    unfold tcCenter at hi
    split at hi
    · exact Or.inl hi
    · exact Or.inr hi

theorem TCSeparated.cube_restrict (h : TCSeparated t s ε) (p : Finset ℕ × Finset ℕ) :
    (cubeMeasure 7).restrict (tcCell t s ε p) = volume.restrict (tcCell t s ε p) := by
  change (Measure.pi (fun _ : Fin 8 => (volume : Measure ℝ).restrict (Ioc 0 1))).restrict _ = _
  rw [← Measure.restrict_pi_pi (fun _ : Fin 8 => (volume : Measure ℝ)) (fun _ => Ioc 0 1)]
  apply Measure.restrict_restrict_of_subset
  intro y hy i _
  exact ⟨(h.mem_cube hy i).1,(h.mem_cube hy i).2.le⟩

theorem tc_box_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : (Fin 8 → ℝ) → E} (h : TCSeparated t s ε) (hF : Integrable F (cubeMeasure 7)) :
    (∫ x in tcBox t s ε, F x ∂cubeMeasure 7) =
      ∑ p ∈ twoSixAssignments, ∫ x in tcCell t s ε p, F x ∂cubeMeasure 7 := by
  rw [tcBox_union t s h.pos]
  exact integral_finset_biUnion twoSixAssignments
    (fun _ _ => tcCell_measurable _ _ _ _)
    (fun _ hp _ hq hne => h.disjoint hp hq hne) (fun _ _ => hF.integrableOn)

end Hopkins
