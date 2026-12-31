import Hopkins.TCBox
import Hopkins.TCCanonical
import Hopkins.TailSchurIdeal

/-!
# Equality of all balanced contributions

A permutation within each cluster carries the two occupation sets to
the canonical ones. The product cube measure, the Jacobian and the
symmetrised ideal integrand are all invariant under these permutations.
-/
noncomputable section
namespace Hopkins
open Finset MeasureTheory

private theorem tc_subtype_card {d : ℕ} (P : Finset ℕ) (hp : P ⊆ range d) :
    Fintype.card {i : Fin d // i.val ∈ P} = P.card := by
  let e : {i : Fin d // i.val ∈ P} ≃ ↥P := {
    toFun := fun i => ⟨i.val.val,i.property⟩
    invFun := fun i => ⟨⟨i.val,mem_range.mp (hp i.property)⟩,i.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_coe _)

private theorem tc_perm_exists {d : ℕ} {P Q : Finset ℕ} (hp : P ⊆ range d)
    (hq : Q ⊆ range d) (he : P.card = Q.card) :
    ∃ σ : Equiv.Perm (Fin d), ∀ i, (σ i).val ∈ Q ↔ i.val ∈ P := by
  let f := fun i : Fin d => i.val ∈ P
  let g := fun i : Fin d => i.val ∈ Q
  have hc : Fintype.card {i // f i} = Fintype.card {i // g i} :=
    (tc_subtype_card _ hp).trans (he.trans (tc_subtype_card _ hq).symm)
  have hc' : Fintype.card {i // ¬ f i} = Fintype.card {i // ¬ g i} := by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,hc]
  let a := Fintype.equivOfCardEq hc
  let b := Fintype.equivOfCardEq hc'
  let σ := (Equiv.sumCompl f).symm.trans ((Equiv.sumCongr a b).trans (Equiv.sumCompl g))
  refine ⟨σ,?_⟩
  intro i
  obtain ⟨u,rfl⟩ := (Equiv.sumCompl f).surjective i
  cases u with
  | inl x =>
    have hu : σ ((Equiv.sumCompl f) (.inl x)) = (a x).val := by
      unfold σ
      rw [Equiv.trans_apply,Equiv.symm_apply_apply]
      rfl
    rw [hu]
    exact iff_of_true (a x).property x.property
  | inr x =>
    have hu : σ ((Equiv.sumCompl f) (.inr x)) = (b x).val := by
      unfold σ
      rw [Equiv.trans_apply,Equiv.symm_apply_apply]
      rfl
    rw [hu]
    exact iff_of_false (b x).property x.property

theorem tc_balanced_perm {p : Finset ℕ × Finset ℕ} (hp : p ∈ twoSixAssignments)
    (hb : twoSixBalanced p) :
    ∃ σ : ClusterPerm, ∀ i, tcUpper tcCanonical (clusterPerm σ i) ↔ tcUpper p i := by
  obtain ⟨hp₁,hp₂⟩ := mem_product.mp hp
  obtain ⟨hq₁,hq₂⟩ := mem_product.mp tcCanonical_mem.1
  obtain ⟨σ,hσ⟩ := tc_perm_exists (mem_powerset.mp hp₁) (mem_powerset.mp hq₁)
    (hb.1.trans tcCanonical_mem.2.1.symm)
  obtain ⟨τ,hτ⟩ := tc_perm_exists (mem_powerset.mp hp₂) (mem_powerset.mp hq₂)
    (hb.2.trans tcCanonical_mem.2.2.symm)
  refine ⟨(σ,τ),?_⟩
  intro i
  cases i using Fin.addCases (m:=2) (n:=6) with
  | left j =>
    rw [clusterPerm_left]
    simpa [tcUpper,j.isLt,(σ j).isLt] using hσ j
  | right j =>
    rw [clusterPerm_right]
    simpa [tcUpper] using hτ j

theorem tc_balanced_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : (Fin 8 → ℝ) → E} (hF : ∀ σ : ClusterPerm, ∀ y, F (y ∘ clusterPerm σ) = F y)
    {p : Finset ℕ × Finset ℕ} (hp : p ∈ twoSixAssignments) (hb : twoSixBalanced p)
    (t s ε : ℝ) :
    (∫ y in tcCell t s ε p, F y ∂cubeMeasure 7) =
      ∫ y in tcCell t s ε tcCanonical, F y ∂cubeMeasure 7 := by
  obtain ⟨σ,hσ⟩ := tc_balanced_perm hp hb
  have hc (i : Fin 8) : tcCenter t s tcCanonical (clusterPerm σ i) = tcCenter t s p i := by
    simp only [tcCenter,hσ,tcPick,clusterPerm_slot]
  have he (y : Fin 8 → ℝ) :
      y ∘ clusterPerm σ ∈ tcCell t s ε p ↔ y ∈ tcCell t s ε tcCanonical := by
    constructor
    · intro hy i
      obtain ⟨j,rfl⟩ := (clusterPerm σ).surjective i
      rw [hc]
      exact hy j
    · intro hy i
      rw [← hc]
      exact hy _
  let e := (MeasurableEquiv.piCongrLeft (fun _ : Fin 8 => ℝ) (clusterPerm σ)).symm
  have hm : MeasurePreserving e (cubeMeasure 7) (cubeMeasure 7) :=
    (measurePreserving_piCongrLeft (fun _ : Fin 8 => unitInterval) (clusterPerm σ)).symm
  rw [← integral_indicator (tcCell_measurable _ _ _ p),
    ← integral_indicator (tcCell_measurable _ _ _ tcCanonical),← hm.integral_comp']
  apply integral_congr_ae
  filter_upwards with y
  change (tcCell t s ε p).indicator F (y ∘ clusterPerm σ) = _
  by_cases hy : y ∈ tcCell t s ε tcCanonical
  · rw [Set.indicator_of_mem ((he y).mpr hy),Set.indicator_of_mem hy,hF]
  · rw [Set.indicator_of_not_mem (mt (he y).mp hy),Set.indicator_of_not_mem hy]

namespace MovingSignData

variable [Palette]
variable {x : ℕ → ℝ} {m : ℕ → ℕ} {f : ℕ → ℕ → ℕ} {q L j : ℕ}
    {u v : ℝ} {a b : ℂ} {z w : ℕ → ℂ} {d : ℝ}
    (h : MovingSignData x q L j u v m f a b z w d)

theorem integrand_permute (hL : 3 ≤ L) (i : ℕ) (σ : ClusterPerm) (y : Fin 8 → ℝ) :
    h.integrand i (y ∘ clusterPerm σ) = h.integrand i y := by
  have hc (k : Fin 8) : h.contours i (clusterPerm σ k) = h.contours i k := by
    simp only [contours,tcPick,clusterPerm_slot]
  have hw : contourNodes (h.contours i) (y ∘ clusterPerm σ) =
      contourNodes (h.contours i) y ∘ clusterPerm σ := by
    funext k
    simp only [contourNodes,Function.comp_apply,hc]
  have hj : contourJacobian (h.contours i) (y ∘ clusterPerm σ) =
      contourJacobian (h.contours i) y := by
    have ht := Equiv.prod_comp (clusterPerm σ) (fun k => logJac (h.contours i k) (y k))
    simp only [hc] at ht
    exact ht
  rw [integrand,integrand,hw,hj,tcIdeal_permute _ _ hL]

theorem cell_balanced (hL : 3 ≤ L) {p : Finset ℕ × Finset ℕ}
    (hp : p ∈ twoSixAssignments) (hb : twoSixBalanced p) (t s ε : ℝ) (i : ℕ) :
    (∫ y in tcCell t s ε p, h.integrand i y ∂cubeMeasure 7) =
      ∫ y in tcCell t s ε tcCanonical, h.integrand i y ∂cubeMeasure 7 :=
  tc_balanced_integral (h.integrand_permute hL i) hp hb t s ε

theorem cell_balanced_norm (hL : 3 ≤ L) {p : Finset ℕ × Finset ℕ}
    (hp : p ∈ twoSixAssignments) (hb : twoSixBalanced p) (t s ε : ℝ) (i : ℕ) :
    (∫ y in tcCell t s ε p, ‖h.integrand i y‖ ∂cubeMeasure 7) =
      ∫ y in tcCell t s ε tcCanonical, ‖h.integrand i y‖ ∂cubeMeasure 7 :=
  tc_balanced_integral (F := fun y => ‖h.integrand i y‖)
    (fun σ y => congrArg norm (h.integrand_permute hL i σ y)) hp hb t s ε

end MovingSignData
end Hopkins
