import TailGuard

/-! Check entire rows of rank inequalities simultaneously. At each
stage b,c,d are the next three exact cumulative count vectors. -/
namespace OPAC.Tail.Packed

def batch (B K V G : Nat) : Nat → Nat → Nat → Nat → Bool
| 0,_,_,_ => true
| m+1,b,c,d =>
  let a := (B^(m+1)*(V-d))%B^K
  let D := G*geom B K + a + c - 2*b
  let guard := G*(geom B K-geom B (max 39 (m+3)))
  (guard &&& D)==guard && batch B K V G m a b c

def tableTest (K : Nat) :=
  batch (radix K) K (allP (radix K) K K) (half K) K 0 0 0

def col (K m : Nat) := series (radix K) (cumulative m) K

theorem pDigit (K i : Nat) (h : i<K) : P i<radix K := by
  have t := Nat.lt_of_le_of_lt (pBound i) (Nat.pow_lt_pow_right (show 1<2 by omega) h)
  rw [double,half,Nat.pow_succ];omega

theorem nextCol (K m : Nat) :
    ((radix K)^(m+1)*(series (radix K) P K-col K (m+3)))%(radix K)^K=col K m := by
  have p : 0<radix K := Nat.lt_trans (by omega) (basePos K)
  unfold col
  rw [complementSeries,shiftSeriesMod]
  have e := stepSeries (radix K) (m+1) K (fun _ => 0) (cumulative m)
    (complement (m+3)) (by intro i; rw [Nat.zero_add,cumulativeStep])
  rw [zeroSeries,Nat.zero_add] at e
  rw [←e,Nat.mod_eq_of_lt (seriesBound p _)]
  exact fun i u => Nat.lt_of_le_of_lt (cumulativeBound m i) (pDigit K i u)

theorem batchProof (K n m : Nat) (h : 39≤n) (u : n<K) (r : m≤n-3)
    (b : Nat) (v : m<b)
    (e : batch (radix K) K (series (radix K) P K) (half K) b
         (col K b) (col K (b+1)) (col K (b+2))=true) :
    ordinary n (m+1)≤ordinary n m := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [batch] at e
    dsimp only at e
    rw [show b+1+2=b+3 by omega,nextCol,show b+1+1=b+2 by omega] at e
    simp only [Bool.and_eq_true,beq_iff_eq] at e
    by_cases eq : m=b
    · subst m
      apply testCorrect (K:=K) (d:=max 39 (b+3)) u (by omega) (by omega)
      rw [biasSeries]
      exact e.1
    · exact ih (by omega) e.2

theorem verified {K n : Nat} (e : tableTest K=true) (h : 39≤n) (u : n<K) :
    RankDecreasing n := by
  intro m r
  apply batchProof K n m h u r K (by omega)
  have z (j : Nat) (l : K≤j) : col K j=0 := vanishingSeries _ _ _ l
  rw [z _ (by omega),z _ (by omega),z _ (by omega),←pSeries (by omega) (basePos K) (pDigit K)]
  exact e

#print axioms verified
end OPAC.Tail.Packed
