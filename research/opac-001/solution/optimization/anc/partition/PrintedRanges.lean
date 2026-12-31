import CrankUnconditional
import TailFirstDrop

/-! Exact counts for the progression ranges in Sections 9 and 11.
    Each index represents a distinct size p*k+r. -/
namespace OPAC.Ranges

def span (p r a b : Nat) := ((List.range b).filter (fun k => decide (a≤p*k+r ∧ p*k+r<b))).length

theorem span_eq (p r a b l n : Nat) (pos : 0<p)
    (g : ∀ k : Nat, a≤p*k+r ∧ p*k+r<b ↔ l≤k ∧ k<l+n) :
    span p r a b=n := by
  let f := fun k : Nat => decide (a≤p*k+r ∧ p*k+r<b)
  have w : ((List.range b).filter f).Perm (List.range' l n) := by
    apply (List.perm_ext_iff_of_nodup (List.Pairwise.filter _ List.nodup_range)
      (List.nodup_range' 1 (by decide))).mpr
    intro k
    simp only [List.mem_filter,List.mem_range,List.mem_range',f,decide_eq_true_eq]
    have c := Nat.mul_le_mul_right k pos
    have d := g k
    constructor
    · intro z;exact ⟨k-l,by omega,by omega⟩
    rintro ⟨i,z,e⟩;omega
  rw [span,w.length_eq,List.length_range']

theorem rankRanges :
    span 5 4 39 16000=3193 ∧ span 7 5 39 16000=2280 ∧
    span 5 4 0 39=7 ∧ span 7 5 0 39=5 := by
  exact ⟨span_eq _ _ _ _ 7 _ (by decide) (by intro;omega),
    span_eq _ _ _ _ 5 _ (by decide) (by intro;omega),
    span_eq _ _ _ _ 0 _ (by decide) (by intro;omega),
    span_eq _ _ _ _ 0 _ (by decide) (by intro;omega)⟩

theorem crankRanges :
    span 5 4 130 16000=3174 ∧ span 7 5 130 16000=2267 ∧ span 11 6 130 16000=1442 ∧
    span 5 4 0 130=26 ∧ span 7 5 0 130=18 ∧ span 11 6 0 130=12 := by
  exact ⟨span_eq _ _ _ _ 26 _ (by decide) (by intro;omega),
    span_eq _ _ _ _ 18 _ (by decide) (by intro;omega),
    span_eq _ _ _ _ 12 _ (by decide) (by intro;omega),
    span_eq _ _ _ _ 0 _ (by decide) (by intro;omega),
    span_eq _ _ _ _ 0 _ (by decide) (by intro;omega),
    span_eq _ _ _ _ 0 _ (by decide) (by intro;omega)⟩

theorem crankDrop {n : Nat} (h : 44≤n) (m : Int) (l : 2≤m) (r : m≤(n:Int)-2) :
    let v : 2≤n := by omega
    (Crank.ordinary v).n (m+1)≤(Crank.ordinary v).n m := by
  intro v
  by_cases u : n<130
  · exact Crank.Tail.decreasingSmall v h u m l (by omega)
  exact Crank.Tail.decreasing v (by omega) m l (by omega)

#print axioms rankRanges
#print axioms crankRanges
#print axioms crankDrop
end OPAC.Ranges
