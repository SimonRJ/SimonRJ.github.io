import CrankFirst
import CrankJZPair
import DissectBoundary
/-! The only possible negative upper residual at m=2 has residual
degree one. These degrees decrease strictly, so there is at most one
such term, absorbed in the positive first residual. -/
namespace OPAC.Crank.JZ
open Fibre
theorem smallPair (a b : Nat) (i : Int) (l : i≤1) : dPP a b i=d b i := by
  induction a with
  | zero => rfl
  | succ a ih =>
    cases a with
    | zero => rfl
    | succ a =>
      rw [pairStep _ _ (by omega),ih,pairLow _ _ _ (by omega),Int.add_zero]

def remain (j : Nat) (n : Int) : Int := if 1≤n-delay (j+2) 2 then 1 else 0

theorem bonusTwo (j : Nat) (n : Int) :
    remain (j+1) n-remain j n ≤ bonus (j+2) 2 n := by
  let k := j+2
  let t := n-delay k 2
  let y := PP (k+1) (k+1+2)
  have c : bonus (j+2) 2 n=dPP (k+1) (k+1+2) t + (y (t-2-k)-y (t-2-k-3)) := by
    change PP (k+1) (k+2+1) t-PP (k+1) (k+2+1) (t-2+1)+PP (k+1) (k+2+1) (t-2-k)-
      PP (k+1) (k+2+1) (t-2-k-3)=_
    rw [show k+2+1=k+1+2 by omega,show t-2+1=t-1 by omega]
    unfold dPP y;omega
  have g : y (t-2-k-3)≤y (t-2-k) := PPgrow _ _ 3 (by decide) (by omega) _
  have e : delay (j+2) 2<delay (j+1+2) 2 := by
    rw [show j+1+2=j+2+1 by omega,delay,delay,enNext (j+2)]
    omega
  have r : remain j n=(if 1≤t then 1 else 0) := rfl
  have w : t=n-delay (j+2) 2 := rfl
  rw [c,r,remain]
  by_cases h : 2≤t
  · have p := dPPGap (k+1) (by unfold k;omega) t h
    split <;> split <;> omega
  rw [smallPair _ _ t (by omega)]
  by_cases a : t<0
  · rw [dNegative _ _ a];split <;> split <;> omega
  rcases (show t=0 ∨ t=1 by omega) with a|a
  · rw [a] at g;rw [a,dZero];split <;> split <;> omega
  · rw [a] at g;rw [a,dOne];split <;> split <;> omega

theorem twoSum (n : Int) (h : 130≤n) (r : Nat) :
    1≤total (List.range (r+1)) (fun j => bonus (j+1) 2 n) := by
  have g : 1+remain r n≤total (List.range (r+1)) (fun j => bonus (j+1) 2 n) := by
    induction r with
    | zero =>
      have u : remain 0 n≤1 := by unfold remain;split <;> omega
      have t := bonusFirst n h
      change 1+remain 0 n≤total [0] (fun j => bonus (j+1) 2 n)
      rw [step,empty,Int.add_zero];exact Int.le_trans (show 1+remain 0 n≤2 by omega) t
    | succ r ih =>
      have a (f : Nat → Int) :
          total (List.range (r+1+1)) f=total (List.range (r+1)) f + f (r+1) := by
        simp [total,List.range_succ,List.sum_append,Int.add_assoc]
      rw [a]
      have t := bonusTwo r n
      rw [show r+1+1=r+2 by omega]
      omega
  have z : 0≤remain r n := by unfold remain;split <;> omega
  omega

theorem crankComparison (m : Nat) (n : Int) (lm : 2≤m) (ln : 130≤n) (hi : (m:Int)+2≤n) :
    Tail.M n (m+1) ≤ Tail.M n m := by
  have e := exactDifference m n (by omega) (by omega)
  by_cases t : m=2
  · subst m
    obtain ⟨r,g⟩ := Nat.exists_eq_succ_of_ne_zero (show n.toNat≠0 by omega)
    rw [g,Nat.succ_eq_add_one] at e
    have w := twoSum n ln r
    have c := boundaryTwo n ln
    omega
  have a := boundaryPos m n (by omega) ln hi
  have w := totalLE (List.range n.toNat) (f:=fun _ => 0) (g:=fun j => bonus (j+1) m n)
    (by intro j;exact bonusPositive _ _ (by omega) (by omega) _)
  rw [totalConst,Int.mul_zero] at w
  omega

#print axioms crankComparison
end OPAC.Crank.JZ
