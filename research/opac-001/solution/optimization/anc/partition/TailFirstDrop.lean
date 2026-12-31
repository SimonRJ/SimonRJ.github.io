import TailWingPay
import DurfeeSelf

/-! The first drop alone has surplus at least two above the
self-conjugate count at every admissible size from 39. -/
namespace OPAC.Tail.Wing
open OPAC.Durfee (natTerm rankTerm rankDifference)
open OPAC.Dissect (total)

def selfTerm (N d : Nat) := B d ((N:Int)-↑(d*d:Nat))

theorem smallSum (N m : Nat) (h : 111≤N) (u : m=2 ∨ m=3) :
    2+total (List.range 7) (selfTerm N) ≤ total (List.range 6) (rankTerm N m) := by
  have q := surplusFive N m h u
  have w : total (List.range 7) (selfTerm N)=smallSelf N := by
    have e : selfTerm N 0=0 := by
      rw [selfTerm,bZero,Durfee.PF.unit,ite_eq_right (by simp;omega)]
    change selfTerm N 0+(selfTerm N 1+(selfTerm N 2+(selfTerm N 3+
      (selfTerm N 4+(selfTerm N 5+(selfTerm N 6+0))))))=_
    rw [e,Int.zero_add,Int.add_zero]
    simp only [selfTerm,smallSelf,Int.add_assoc]
    rfl
  have v : total (List.range 6) (rankTerm N m)=firstFive N m := by
    have e : rankTerm N m 0=0 := by
      rw [rankTerm,Durfee.zeroD,ite_eq_right (by simp;omega)]
    change rankTerm N m 0+(rankTerm N m 1+(rankTerm N m 2+(rankTerm N m 3+
      (rankTerm N m 4+(rankTerm N m 5+0)))))=_
    rw [e,natTerm N m 1 (by omega),natTerm N m 2 (by omega),natTerm N m 3 (by omega),
      natTerm N m 4 (by omega),natTerm N m 5 (by omega)]
    simp only [firstFive,Int.zero_add,Int.add_zero,Int.add_assoc]
  rw [w,v]
  exact q

theorem sums (N m d : Nat) (h : 111≤N) (u : m=2 ∨ m=3) (lo : 6≤d) :
    2+total (List.range (d+1)) (selfTerm N) ≤ total (List.range d) (rankTerm N m) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lo
  clear lo
  induction j with
  | zero => exact smallSum _ _ h u
  | succ j ih =>
    have t : selfTerm N (6+j+1) ≤ rankTerm N m (6+j) := covers u (by omega) _
    rw [←Nat.add_assoc]
    have append (f : Nat → Int) (k : Nat) : total (List.range (k+1)) f=total (List.range k) f+f k := by
      simp [total,List.range_succ,List.sum_append]
    rw [append (selfTerm N),append (rankTerm N m)]
    omega

theorem firstLarge (N m : Nat) (h : 111≤N) (u : m=2 ∨ m=3) :
    (s N:Int)+2 ≤ ordinary N m - ordinary N (m+1) := by
  have v := sums N m (N+1) h u (by omega)
  rw [←rankDifference] at v
  have append : total (List.range (N+1+1)) (selfTerm N)=(s N:Int)+selfTerm N (N+1) := by
    rw [selfSquares]
    change total (List.range (N+1+1)) (selfTerm N)=total (List.range (N+1)) (selfTerm N)+_
    simp [total,List.range_succ,List.sum_append,Int.add_assoc]
  rw [append] at v
  have t : 0≤selfTerm N (N+1) := bPos _ _
  omega

end OPAC.Tail.Wing
namespace OPAC.Tail

theorem firstDropAll (N p : Nat) (ok : admissible N p) (h : 39≤N) :
    (s N:Int)+2 ≤ a N (p/2)-a N (p/2+1) := by
  by_cases b : N<111
  · exact firstCentralDrop N p ok h b
  have u : p/2=2 ∨ p/2=3 := by unfold admissible at ok;omega
  unfold a
  rw [unchanged N (p/2) (by omega),unchanged N (p/2+1) (by omega)]
  exact Wing.firstLarge _ _ (by omega) u

theorem firstDropBelow16000 (N p : Nat) (ok : admissible N p) (h : 39≤N) (_b : N<16000) :
    (s N:Int)+2 ≤ a N (p/2)-a N (p/2+1) := firstDropAll _ _ ok h

#print axioms Wing.firstLarge
#print axioms firstDropAll
#print axioms firstDropBelow16000
end OPAC.Tail
