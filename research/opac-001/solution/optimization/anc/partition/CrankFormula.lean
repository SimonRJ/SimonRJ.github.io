import CrankRecurrence
import DissectTransform

/-! The alternating partition-number formula of Section 11, including
the central crank. The summation index r is j−1. The conventional
correction for sizes zero and one is used only in the recurrence. -/
namespace OPAC.Crank.Tail.Formula
open OPAC.Dissect
noncomputable section

theorem nextA (n : Int) (m : Nat) :
    A n m=P0 (n-m)-A (n-m) (m+1:Int) := by
  cases m with
  | zero =>
    have h := totalA n
    simp only [Int.natCast_zero,Int.sub_zero,Int.zero_add]
    omega
  | succ m =>
    have h := alternating n m
    rw [Int.natCast_succ,show (m:Int)+2=m+1+1 by omega] at h
    rw [Int.natCast_succ];exact h

def arg (n m j : Nat) : Int := n-(j:Int)*m-j*((j:Int)-1)/2

theorem move (n m j : Nat) :
    arg n m (j+1)=arg n m j-↑(m+j:Nat) := by
  simp only [arg,Int.natCast_add,Int.natCast_one]
  rw [show ((j:Int)+1)*(j+1-1)=j*((j:Int)-1)+2*j by grind,
      show ((j:Int)+1)*m=j*(m:Int)+m by grind]
  omega

theorem past (n m j : Nat) : arg n m j≤(n:Int)+1-j := by
  induction j with
  | zero => simp [arg];omega
  | succ j ih =>
    rw [move]
    by_cases e : j=0
    · subst j;simp [arg];omega
    · omega

theorem expand (n m f j : Nat) (d : n<j+f) :
    sigma j*A (arg n m j) (m+j:Nat) =
    total (List.range f) (fun r => sigma (j+r)*P0 (arg n m (j+r+1))) := by
  induction f generalizing j with
  | zero =>
    have t := past n m j
    rw [Aempty _ _ (by omega),Int.mul_zero]
    rfl
  | succ f ih =>
    have q := ih (j+1) (by omega)
    rw [nextA,←move,Int.mul_sub,←Int.natCast_succ,show (m+j).succ=m+(j+1) by omega]
    rw [Int.natCast_succ,sigSucc,Int.neg_mul] at q
    rw [List.range_succ_eq_map]
    simp only [total,List.map_cons,List.map_map,List.sum_cons,Function.comp_def,Nat.add_zero,
      Nat.succ_eq_add_one,Int.natCast_add,Int.natCast_zero,Int.natCast_one,Int.add_zero] at q ⊢
    have g : (fun i : Nat => sigma ((j:Int)+(i+1))*P0 (arg n m (j+(i+1)+1))) =
        (fun i : Nat => sigma ((j:Int)+1+i)*P0 (arg n m (j+1+i+1))) := by
      funext i
      rw [show (j:Int)+(i+1)=j+1+i by omega,show j+(i+1:Nat)=j+1+i by omega]
    rw [g];omega

theorem cumulative (n m f : Nat) (h : n<f) :
    A n m=total (List.range f) (fun r => sigma r*P0 (arg n m (r+1))) := by
  simpa [show sigma 0=1 by decide,show arg n m 0=n by simp [arg]] using
    expand n m f 0 (by omega)

theorem sign (r : Nat) : sigma r=(-1:Int)^r := by
  induction r with
  | zero => decide
  | succ r ih => rw [Int.natCast_succ,sigSucc,Int.pow_succ,ih];simp

def summand (n m r : Nat) : Int :=
  let j := (r:Int)+1
  (-1:Int)^r*(P0 ((n:Int)-m*j-j*(j-1)/2)-P0 ((n:Int)-m*j-j*(j-1)/2-j))

theorem term (n m r : Nat) :
    summand n m r=sigma r*(P0 (arg n m (r+1))-P0 (arg n m (r+1)-(r+1:Int))) := by
  simp only [summand,arg,Int.natCast_succ,sign,Int.mul_comm (m:Int) ((r:Int)+1)]

theorem vanishes (n m r : Nat) (h : n<r) : summand n m r=0 := by
  have a := past n m (r+1)
  rw [term,P0,P0,ite_eq_left (by omega),ite_eq_left (by omega),Int.sub_self,Int.mul_zero]

theorem expansion (n m f : Nat) (h : n<f) :
    M n m=total (List.range f) (summand n m) := by
  rw [←Astep _ _ (by omega),←Int.natCast_succ,cumulative _ _ f h,cumulative _ _ f h,totalSub]
  apply totalBy
  intro r _
  rw [term,Int.mul_sub,show arg n (m+1) (r+1)=arg n m (r+1)-(r+1:Int) by
    simp only [arg,Int.natCast_succ];grind]

theorem exactM (n m : Nat) :
    M n m=total (List.range (n+1)) (summand n m) :=
  expansion n m _ (by omega)

theorem crankFormula (n m f : Nat) (v : 2≤n) (h : n<f) :
    (ordinary v).n m=total (List.range f) (fun r =>
      let j := (r:Int)+1
      (-1:Int)^r*(P0 ((n:Int)-m*j-j*(j-1)/2)-P0 ((n:Int)-m*j-j*(j-1)/2-j))) := by
  change (ordinary v).n m=total (List.range f) (summand n m)
  simpa only [M,Int.toNat_natCast,dite_eq_left v] using expansion n m f h

theorem exactCrank (n m : Nat) (v : 2≤n) :
    (ordinary v).n m=total (List.range (n+1)) (summand n m) := by
  simpa only [M,Int.toNat_natCast,dite_eq_left v] using exactM n m

#print axioms vanishes
#print axioms exactM
#print axioms exactCrank
#print axioms crankFormula
end
end OPAC.Crank.Tail.Formula
