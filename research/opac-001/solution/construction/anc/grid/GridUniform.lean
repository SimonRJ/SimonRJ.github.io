import DissectClosed

namespace OPAC.Dissect
set_option maxHeartbeats 0

-- Dissection coefficients at twice the ordinary area vanish on both progressions.
theorem vanishAt (p n : Nat) (h : (p=5 ∧ n%5=4) ∨ (p=7 ∧ n%7=5)) (i : Fin p) :
    ordinaryRank p i.val (2*n)=0 := by
  rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · exact zero5 _ _ (by omega) (by omega)
  · exact zero7 _ _ (by omega) (by omega)

-- Finite presentations are used only to interpret the zero coefficient.
theorem uniformHere (p n : Nat) (h : (p=5 ∧ n%5=4) ∨ (p=7 ∧ n%7=5))
    (l : List Shape) (nd : l.Nodup) (m : ∀ x, x∈l ↔ IsPart x ∧ x.sum=n) (i : Fin p) :
    (l.filter (fun x=>decide (rank x%p=i.val))).length =
    (l.filter (fun x=>decide (rank x%p=0))).length := by
  have C (l : List Shape) (k : Int) : (((l.filter (fun x=>decide (rank x%p=k))).length) : Int) =
       total l (fun x=>if rank x%p=k then 1 else 0) := by
    unfold total
    induction l with
    | nil => rfl
    | cons a l ih => by_cases v : rank a%p=k <;> simp [v,ih] <;> omega
  have E : (((l.filter (fun x=>decide (rank x%p=i.val))).length) : Int) -
      (((l.filter (fun x=>decide (rank x%p=0))).length) : Int)=ordinaryRank p i.val (2*n) := by
    rw [C,C,totalSub,ordinaryRank]
    rw [evalGen _ _ _ _ l nd (fun x hx => ((m _).mp hx).1)
      (by intro x a b;rw [m];exact ⟨a,by omega⟩)]
    apply totalBy
    intro x hx
    have hs := ((m _).mp hx).2
    simp only [atN,hs,↓reduceIte,mono,e]
    rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩ <;> (repeat' split) <;> omega
  rw [vanishAt p n h i] at E
  omega
#print axioms vanishAt
#print axioms uniformHere
end OPAC.Dissect
