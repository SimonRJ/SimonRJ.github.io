import VariationRankSum
import VariationInduction

/-! The only possible loss among all squares of side at least six is
one unit at the unique square with one box left over. The prefix bound
reserves that unit until the square in question is passed. -/
namespace OPAC.Durfee
open Dissect

def SmallBound := ∀ (N m : Nat), 1000<N → 3*m<N+3 →
  1 ≤ D 1 m (N-1) + D 2 m (N-4) + D 3 m (N-9) + D 4 m (N-16) + D 5 m (N-25)

theorem natTerm (N m d : Nat) (h : d*d≤N) :
    rankTerm N m d=D d m (N-d*d) := by
  unfold rankTerm D
  rw [Int.natCast_sub h]

theorem firstPrefix (small : SmallBound) (N m : Nat) (h : 1000<N) (u : 3*m<N+3) :
    1 ≤ total (List.range 6) (rankTerm N m) := by
  have w := small N m h u
  have z : rankTerm N m 0=0 := by
    unfold rankTerm
    rw [zeroD,ite_eq_right (by simp;omega)]
  change 1 ≤ rankTerm N m 0+(rankTerm N m 1+(rankTerm N m 2+
    (rankTerm N m 3+(rankTerm N m 4+(rankTerm N m 5+0)))))
  rw [z,natTerm N m 1 (by omega),natTerm N m 2 (by omega),natTerm N m 3 (by omega),
    natTerm N m 4 (by omega),natTerm N m 5 (by omega)]
  change 1 ≤ 0+(D 1 m (N-1)+(D 2 m (N-4)+(D 3 m (N-9)+(D 4 m (N-16)+(D 5 m (N-25)+0)))))
  omega

theorem reserveNext (base : T5bound) (N m d : Nat) (hd : 6≤d) :
    (if (d+1)*(d+1)+1≤N then 1 else (0:Int)) ≤
      (if d*d+1≤N then 1 else (0:Int)) + rankTerm N m d := by
  have w := largeDropZ base d hd m (N-↑(d*d:Nat):Int)
  have e : d*d<(d+1)*(d+1) := by rw [Nat.succ_mul,Nat.mul_succ];omega
  unfold rankTerm
  unfold lower at w
  split at w <;> repeat' first | split at w | split | omega

theorem prefixBound (base : T5bound) (small : SmallBound) (N m : Nat) (h : 1000<N)
    (u : 3*m<N+3) (d : Nat) (hd : 6≤d) :
    (if d*d+1≤N then 1 else (0:Int)) ≤ total (List.range d) (rankTerm N m) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hd
  clear hd
  induction j with
  | zero =>
    have a := firstPrefix small N m h u
    change (if 6*6+1≤N then 1 else (0:Int)) ≤ total (List.range 6) (rankTerm N m)
    split <;> omega
  | succ j ih =>
    have z := reserveNext base N m (6+j) (by omega)
    unfold total at ih ⊢
    rw [←Nat.add_assoc,List.range_succ,List.map_append,List.sum_append,
      List.map_singleton,List.sum_singleton]
    omega

theorem rankDecreasing (base : T5bound) (small : SmallBound) (N : Nat) (h : 39≤N) :
    Tail.RankDecreasing N := by
  refine Tail.thirdRanks N ?_ h
  intro b m r
  have a := prefixBound base small N m b r (N+1) (by omega)
  rw [←rankDifference] at a
  split at a <;> omega

#print axioms rankDecreasing
end OPAC.Durfee
