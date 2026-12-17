import InventoryProduct

/-!
Group the Euler factors by bidegree. For each (r,j) take one label per
primitive color and, if r is even and j ≡ 2 (mod 4), one additional label
per primitive color of bidegree (r/2,j/2). The primitive counts themselves
are fixed by the triangular recurrence proved in BinaryWords.
-/
namespace Valley
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {n r j : ℕ} {m : ℕ → ℕ}

def primitiveCount (r j : ℕ) := (colors r j).card

def labelNumber (r j : ℕ) := primitiveCount r j +
  if r%2=0 ∧ j%4=2 then primitiveCount (r/2) (j/2) else 0

def groupedProduct (n : ℕ) : Series :=
  ∏ r ∈ range (n+2), ∏ j ∈ range (r+1), factor n r j ^ labelNumber r j

def labels (r j : ℕ) : Finset Label :=
  ((colors r j).image fun c => (c,false)) ∪
  (if r%2=0 ∧ j%4=2 then (colors (r/2) (j/2)).image fun c => (c,true) else ∅)

theorem mem_labels {l : Label} : l ∈ labels r j ↔ l.valid ∧ l.length=r ∧ l.degree=j := by
  obtain ⟨c,b⟩ := l
  cases b
  · by_cases h : r%2=0 ∧ j%4=2 <;>
      simp [labels,h,mem_colors,Label.valid,Label.length,Label.degree]
  by_cases h : r%2=0 ∧ j%4=2 <;>
    simp [labels,h,mem_colors,Label.valid,Label.length,Label.degree] <;> omega

theorem labels_card (r j : ℕ) : (labels r j).card=labelNumber r j := by
  have inj (b : Bool) : Function.Injective (fun c : Color => (c,b)) := by
    intro a d e
    exact congrArg Prod.fst e
  have disj : Disjoint ((colors r j).image fun c => (c,false))
      ((colors (r/2) (j/2)).image fun c => (c,true)) := by
    apply disjoint_left.mpr
    intro x h h'
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    obtain ⟨d,_,e⟩ := mem_image.mp h'
    simp at e
  unfold labels labelNumber primitiveCount
  split
  · rw [card_union_of_disjoint disj,card_image_of_injective _ (inj false),
      card_image_of_injective _ (inj true)]
  rw [union_empty,card_image_of_injective _ (inj false),add_zero]

theorem slot_group (n r j : ℕ) (hr : r∈range (n+2)) :
    ((slots n).filter fun l => l.length=r).filter (fun l => l.degree=j) = labels r j := by
  ext l
  simp only [mem_filter,mem_slots,mem_labels]
  have t:=mem_range.mp hr
  exact ⟨fun h => ⟨h.1.1.1,h.1.2,h.2⟩,fun h => ⟨⟨⟨h.1,by omega⟩,h.2.1⟩,h.2.2⟩⟩

theorem grouped_eq (n : ℕ) : inventoryProduct n = groupedProduct n := by
  have outer (l : Label) (h : l ∈ slots n) : l.length∈range (n+2) :=
    mem_range.mpr (Nat.lt_succ_of_le (mem_slots.mp h).2)
  rw [inventoryProduct,groupedProduct,←prod_fiberwise_of_maps_to outer]
  apply prod_congr rfl
  intro r hr
  have inner (l : Label) (h : l ∈ (slots n).filter (fun l => l.length=r)) :
      l.degree∈range (r+1) := by
    have t := (mem_filter.mp h).2
    have u := l.bound.2
    exact mem_range.mpr (by omega)
  rw [←prod_fiberwise_of_maps_to inner]
  apply prod_congr rfl
  intro j _
  rw [slot_group n r j hr,←labels_card,←prod_const]
  apply prod_congr rfl
  intro l hl
  obtain ⟨_,a,b⟩ := mem_labels.mp hl
  rw [a,b]

theorem signed_grouped (part : Partition n m) (k : ℕ) :
    signedRow n m k = groupedProduct n (k,m) := by rw [signed_product part,grouped_eq]

theorem hook_grouped_zero (part : Partition n m) :
    hookRow n m 0 = groupedProduct n (0,m) := by rw [←signed_zero,signed_grouped part]

theorem hook_grouped_succ (part : Partition n m) (k : ℕ) :
    hookRow n m (k+1)+hookRow n m k = groupedProduct n (k+1,m) := by
  rw [←signed_succ,signed_grouped part]

theorem problem_grouped : Problem ↔
    ∀ n m, Partition n m → ∃ a : ℕ → ℤ, Band.Unimodal a ∧
      a 0 = groupedProduct n (0,m) ∧
      (∀ k, a (k+1)+a k = groupedProduct n (k+1,m)) := by
  rw [problem_product]
  simp_rw [grouped_eq]

#print axioms mem_labels
#print axioms labels_card
#print axioms grouped_eq
#print axioms signed_grouped
#print axioms hook_grouped_zero
#print axioms hook_grouped_succ
#print axioms problem_grouped
end
end Valley
