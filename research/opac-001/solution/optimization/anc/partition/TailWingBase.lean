import TailWingStep

/-! At side six the normalized lower bound has a short periodic
description. The table is verified by a four-factor recurrence. -/
namespace OPAC.Tail.Wing
open OPAC.Durfee (rho atomUnique)
open OPAC.Durfee.PF

def initial : List Int :=
  [0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,2,3,5,7,10,12,17,20,25,28,34,37,42,44,49,50,54,53,57,56,58]

def model (n : Int) : Int :=
  if n<0 then 0 else
  if n<36 then initial[n.toNat]?.getD 0 else
  if n%4=0 then 56 else if n%4=2 then 57 else 59

theorem modelLow : low model := by intro n h;rw [model,ite_eq_left h]

def seed (n : Int) := unit (n-13)+unit (n-16)+unit (n-18)+unit (n-21)

theorem seedEq : delta 1 (A 0)=seed := by
  funext n
  have g (i : Int) : E 0 (n-i)-E 0 (n-↑(1:Nat)-i)=unit (n-i) := by
    rw [show n-↑(1:Nat)-i=n-i-↑(1:Nat) by omega,←bZero]
    exact congrFun (eStep 0) (n-i)
  have := g 13;have := g 16;have := g 18;have := g 21
  unfold delta A seed
  omega

def reduce (f : Series) := delta 1 (delta 2 (delta 4 (delta 6 f)))
def rhs := delta 7 (delta 9 (delta 11 seed))

theorem reduceA : reduce (rho 6 (A 6))=rhs := by
  change reduce (delta 12 (delta 11 (delta 10 (delta 9 (delta 8 (delta 7 (A 6)))))))=_
  rw [deltaSwap 12 11,deltaSwap 12 10,deltaSwap 12 9,deltaSwap 12 8,deltaSwap 12 7,
    show delta 12 (A 6)=A 5 from evenA 5,
    deltaSwap 10 9,deltaSwap 10 8,deltaSwap 10 7,show delta 10 (A 5)=A 4 from evenA 4,
    deltaSwap 8 7,show delta 8 (A 4)=A 3 from evenA 3,reduce,
    deltaSwap 6 11,deltaSwap 6 9,deltaSwap 6 7,show delta 6 (A 3)=A 2 from evenA 2,
    deltaSwap 4 11,deltaSwap 4 9,deltaSwap 4 7,show delta 4 (A 2)=A 1 from evenA 1,
    deltaSwap 2 11,deltaSwap 2 9,deltaSwap 2 7,show delta 2 (A 1)=A 0 from evenA 0,
    deltaSwap 1 11,deltaSwap 1 9,deltaSwap 1 7,seedEq,deltaSwap 9 7,deltaSwap 11 7,
    deltaSwap 11 9,rhs]

theorem modelEq : reduce model=rhs := by
  have h : ∀ i ∈ List.range 50, reduce model i=rhs i := by decide +kernel
  funext n
  by_cases a : n<0
  · have ml : low (reduce model) :=
      deltaLow _ (deltaLow _ (deltaLow _ (deltaLow _ modelLow)))
    have sl : low seed := by
      intro z u
      rw [seed,unitLow _ (by omega),unitLow _ (by omega),unitLow _ (by omega),unitLow _ (by omega)]
      rfl
    have rl : low rhs := deltaLow _ (deltaLow _ (deltaLow _ sl))
    rw [ml n a,rl n a]
  by_cases b : n<50
  · simpa only [Int.toNat_of_nonneg (show 0≤n by omega)] using h n.toNat (List.mem_range.mpr (by omega))
  have z (i : Int) (l : 40≤i) : delta 4 model i=0 := by
    rw [delta,model,model,ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (show ¬i-↑(4:Nat)<0 by omega),ite_eq_right (show ¬i-↑(4:Nat)<36 by omega),
      show (i-↑(4:Nat))%4=i%4 by omega,Int.sub_self]
  have f (i : Int) (l : 46≤i) : delta 6 (delta 4 model) i=0 := by
    rw [delta,z i (by omega),z _ (by omega),Int.sub_zero]
  have g (i : Int) (l : 21<i) : seed i=0 := by
    simp only [seed,unit,ite_eq_right (show ¬i-13=0 by omega),ite_eq_right (show ¬i-16=0 by omega),
      ite_eq_right (show ¬i-18=0 by omega),ite_eq_right (show ¬i-21=0 by omega)]
    omega
  have j (i : Int) (l : 32<i) : delta 11 seed i=0 := by
    rw [delta,g i (by omega),g _ (by omega),Int.sub_zero]
  have k (i : Int) (l : 41<i) : delta 9 (delta 11 seed) i=0 := by
    rw [delta,j i (by omega),j _ (by omega),Int.sub_zero]
  have near (i : Int) (l : 48≤i) : delta 2 (delta 6 (delta 4 model)) i=0 := by
    rw [delta,f _ (by omega),f _ (by omega),Int.sub_zero]
  rw [reduce,deltaSwap 4 6,delta,near _ (by omega),near _ (by omega),rhs,delta,
      k _ (by omega),k _ (by omega)]

theorem modelTrue : rho 6 (A 6)=model := by
  have u : low (rho 6 (A 6)) := OPAC.Durfee.factorsLow _ _ _ (aLow _)
  have e := reduceA.trans modelEq.symm
  have peel (k : Nat) (p : 0<k) (f g : Series) (l : low f) (r : low g)
      (w : delta k f=delta k g) : f=g := atomUnique k p f g l r w
  exact peel 6 (by decide) _ _ u modelLow (peel 4 (by decide) _ _ (deltaLow _ u)
    (deltaLow _ modelLow) (peel 2 (by decide) _ _ (deltaLow _ (deltaLow _ u))
    (deltaLow _ (deltaLow _ modelLow)) (peel 1 (by decide) _ _ (deltaLow _ (deltaLow _ (deltaLow _ u)))
    (deltaLow _ (deltaLow _ (deltaLow _ modelLow))) e)))

#print axioms modelTrue
end OPAC.Tail.Wing
