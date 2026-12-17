import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Positivity of the fixed-occupancy sum from its interval bounds.
The proof subtracts the smallest positive weight before recursing. -/
namespace SlotLayers
open Finset
variable {α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]

def Segment (I : Finset ℕ) (p : ℕ) : Prop :=
  p ∈ I ∧ ∀ i ∈ I, ∀ k ∈ I, ∀ j, i ≤ j → j ≤ k → j ∈ I

def RisesFalls (p : ℕ) (w : ℕ → α) : Prop :=
  (∀ i j, i ≤ j → j ≤ p → w i ≤ w j) ∧
  (∀ i j, p ≤ i → i ≤ j → w j ≤ w i)

omit [CommRing α] [IsStrictOrderedRing α] in
theorem layer (I : Finset ℕ) (p : ℕ) (h : Segment I p)
    (w : ℕ → α) (hw : RisesFalls p w) (x : α)
    (yes : ∃ i ∈ I, x < w i) : Segment (I.filter fun i => x < w i) p := by
  obtain ⟨i,_,hi⟩ := yes
  constructor
  · simp only [mem_filter]
    refine ⟨h.1, hi.trans_le ?_⟩
    rcases le_total i p with a|b
    · exact hw.1 _ _ a le_rfl
    · exact hw.2 _ _ le_rfl b
  intro a ha b hb j l r
  simp only [mem_filter] at ha hb ⊢
  refine ⟨h.2 a ha.1 b hb.1 j l r,?_⟩
  rcases le_total j p with u|v
  · exact ha.2.trans_le (hw.1 _ _ l u)
  · exact hb.2.trans_le (hw.2 _ _ v r)

theorem weighted (f : ℕ → α) (p : ℕ) (ok : ∀ J, Segment J p → 0 < ∑ j ∈ J, f j)
    (I : Finset ℕ) (h : Segment I p) (w : ℕ → α) (hw : RisesFalls p w)
    (pos : ∀ j ∈ I, 0 < w j) : 0 < ∑ j ∈ I, w j * f j := by
  induction I using Finset.strongInductionOn generalizing w with
  | _ I ih =>
    obtain ⟨m,hm,low⟩ := I.exists_min_image w ⟨p,h.1⟩
    let J := I.filter (fun j => w m < w j)
    have reduce : J ⊂ I := by
      refine ⟨filter_subset _ _, ?_⟩
      intro hsub
      have := hsub hm
      simp [J] at this
    let v := fun j => w j - w m
    have hv : RisesFalls p v := by
      constructor
      · intro a b ab bp; unfold v; linarith only [hw.1 a b ab bp]
      · intro a b pa ab; unfold v; linarith only [hw.2 a b pa ab]
    have b : 0 ≤ ∑ j ∈ J, v j * f j := by
      by_cases yes : ∃ j ∈ I, w m < w j
      · exact (ih J reduce (layer I p h w hw (w m) yes) v hv
          (fun j hj => sub_pos.mpr (mem_filter.mp hj).2)).le
      have zero : J = ∅ := by
        ext j; simp; intro hj
        exact yes ⟨j,(mem_filter.mp hj).1,(mem_filter.mp hj).2⟩
      simp [zero]
    have sumI : (∑ j ∈ J, v j * f j) = (∑ j ∈ I, v j * f j) := by
      apply sum_subset reduce.1
      intro j hj hno
      have hi : w j ≤ w m := le_of_not_gt (fun u => hno (mem_filter.mpr ⟨hj,u⟩))
      simp [v, le_antisymm hi (low j hj)]
    rw [sumI] at b
    have c := add_pos_of_pos_of_nonneg (mul_pos (pos m hm) (ok I h)) b
    rw [mul_sum,←sum_add_distrib] at c
    convert c using 1
    apply sum_congr rfl
    intro j _
    unfold v
    ring

#print axioms layer
#print axioms weighted
end SlotLayers
