import Hopkins.TailSchurGroups
import Hopkins.Balance

/-!
# Counting all same-saddle Vandermonde pairs

The occupation sets are those of the assignment sum. A same-saddle
pair contributes a full inverse rank. The remaining half rank power
per coordinate comes from the one-dimensional changes of variables.
-/
namespace Hopkins
open Finset

def collisionPairs (d : ℕ) (S : Finset ℕ) :=
  (gaussianPairs d).filter fun p => p.1.val ∈ S ↔ p.2.val ∈ S

theorem mem_collisionPairs {d : ℕ} {S : Finset ℕ} {p : Fin d × Fin d} :
    p ∈ collisionPairs d S ↔ p.1 < p.2 ∧ (p.1.val ∈ S ↔ p.2.val ∈ S) := by
  simp [collisionPairs,gaussianPairs]

theorem collisionPairs_count {d : ℕ} {S : Finset ℕ} (hS : S ⊆ range d) :
    2 * (collisionPairs d S).card + d = S.card ^ 2 + (d-S.card)^2 := by
  let U := (univ : Finset (Fin d)).filter fun i => i.val ∈ S
  have hU : U.card = S.card := by
    refine card_bij (fun i _ => i.val) (fun i hi => (mem_filter.mp hi).2)
      (fun _ _ _ _ he => Fin.ext he) ?_
    exact fun i hi => ⟨⟨i,mem_range.mp (hS hi)⟩,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
  have hV : Uᶜ.card = d-S.card := by simp [card_compl,hU]
  let P := collisionPairs d S
  let e := Equiv.prodComm (Fin d) (Fin d)
  have he : P ∪ P.map e.toEmbedding = U.offDiag ∪ Uᶜ.offDiag := by
    ext ⟨i,j⟩
    simp [P,e,mem_collisionPairs,U]
    rcases lt_trichotomy i j with h|h|h
    · simp [h,h.ne,not_lt_of_ge h.le]
      tauto
    · simp [h]
    · simp [h,h.ne',not_lt_of_ge h.le]
      tauto
  have hd : Disjoint P (P.map e.toEmbedding) := by
    refine disjoint_left.mpr fun p h₁ h₂ => ?_
    exact (lt_asymm (mem_collisionPairs.mp h₁).1
      (mem_collisionPairs.mp (mem_map_equiv.mp h₂)).1)
  have hd' : Disjoint U.offDiag Uᶜ.offDiag := by
    refine disjoint_left.mpr fun p h₁ h₂ => ?_
    exact (mem_compl.mp (mem_offDiag.mp h₂).1) (mem_offDiag.mp h₁).1
  have h := congrArg Finset.card he
  rw [card_union_of_disjoint hd,card_union_of_disjoint hd',card_map,offDiag_card,offDiag_card,
    hU,hV] at h
  have hk : S.card ≤ d := by simpa using card_le_card hS
  have hsq (n : ℕ) : n ≤ n*n := by simpa [sq] using Nat.le_self_pow (by decide : 2 ≠ 0) n
  have hl := hsq S.card
  have hr := hsq (d-S.card)
  rw [sq,sq]
  dsimp only [P] at h
  omega

theorem collisionPairs_power {m : ℕ} {S : Finset ℕ} (hS : S ⊆ range (2*m)) :
    (collisionPairs (2*m) S).card + m = saddlePower m S.card := by
  rw [saddlePower,← collisionPairs_count hS]
  omega

theorem twoSix_collisions {i : Finset ℕ × Finset ℕ} (hi : i ∈ twoSixAssignments) :
    (collisionPairs 2 i.1).card + (collisionPairs 6 i.2).card + 4 = twoSixPower i := by
  obtain ⟨ha,hb⟩ := mem_product.mp hi
  have h1 := collisionPairs_power (m:=1) (mem_powerset.mp ha)
  have h2 := collisionPairs_power (m:=3) (mem_powerset.mp hb)
  rw [twoSixPower,← h1,← h2]
  simp only [Nat.reduceMul]
  omega

end Hopkins
