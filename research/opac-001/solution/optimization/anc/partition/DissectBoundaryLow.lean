import CrankNEW
import CrankJZDiff
/-!
The contribution outside the paired terms of Garvan's series.
The factor thin r counts partitions with allowed parts 4 to r.
-/
namespace OPAC.Crank.JZ
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

def thin (r : Nat) (t : Int) := P r t-P r (t-2)-P r (t-3)+P r (t-5)
def extra (r : Nat) (t : Int) :=
  -P r (t-1)+P r (t-2)+P r (t-3)-P r (t-r-5)

theorem thinStep (r : Nat) (h : 1≤r) (t : Int) :
    thin (r+1) t=thin r t + thin (r+1) (t-r-1) := by
  unfold thin
  rw [Pstep r h t,Pstep r h (t-2),Pstep r h (t-3),Pstep r h (t-5)]
  rw [show t-↑(r+1:Nat)=t-r-1 by omega,show t-2-↑(r+1:Nat)=t-r-1-2 by omega,
    show t-3-↑(r+1:Nat)=t-r-1-3 by omega,show t-5-↑(r+1:Nat)=t-r-1-5 by omega];omega

theorem thinThree (t : Int) : thin 3 t=unit t := by
  have a := Pstep 2 (by decide) t
  have b := Pstep 2 (by decide) (t-2)
  have c := Pstep 1 (by decide) t
  change P 3 t=P 2 t+P 3 (t-3) at a
  change P 3 (t-2)=P 2 (t-2)+P 3 (t-2-3) at b
  change P 2 t=unit t+P 2 (t-2) at c
  rw [show t-2-3=t-5 by omega] at b
  unfold thin;omega

theorem thinNeg (r : Nat) (t : Int) (h : t<0) : thin r t=0 := by
  rw [thin,Plow r _ h,Plow r _ (by omega),Plow r _ (by omega),Plow r _ (by omega)]
  rfl

theorem thinFour (t : Int) (h : 0≤t) : thin 4 t=if t%4=0 then 1 else 0 := by
  refine descend 4 (by decide) (fun i => thin 4 i=if i%4=0 then 1 else 0) ?_ t h
  intro i v ih
  rw [thinStep 3 (by decide),thinThree,show i-↑(3:Nat)-1=i-4 by omega]
  by_cases z : i<4
  · rw [thinNeg _ _ (by omega)];unfold unit;split <;> split <;> omega
  have e := ih (by omega)
  change thin 4 (i-4)=_ at e
  rw [e,unit,ite_eq_right (by omega)]
  split <;> split <;> omega

theorem thinFiveSmall : ∀ i : Fin 20, thin 5 i.val≤1 := by decide +kernel
theorem thinFive (t : Int) (h : 0≤t) : thin 5 t≤t/20+1 := by
  refine descend 20 (by decide) (fun i => thin 5 i≤i/20+1) ?_ t h
  intro i v ih
  by_cases z : i<20
  · have k := thinFiveSmall ⟨i.toNat,by omega⟩
    simp only [Int.toNat_of_nonneg v] at k;omega
  have e := ih (by omega)
  change thin 5 (i-20)≤(i-20)/20+1 at e
  have a (x : Int) : thin 5 x=thin 4 x + thin 5 (x-5) := by
    rw [thinStep 4 (by decide),show x-↑(4:Nat)-1=x-5 by omega]
  rw [a i,a (i-5),show i-5-5=i-10 by omega,a (i-10),show i-10-5=i-15 by omega,
      a (i-15),show i-15-5=i-20 by omega]
  rw [thinFour _ (by omega),thinFour _ (by omega),thinFour _ (by omega),thinFour _ (by omega)]
  (repeat' split) <;> omega

theorem pTwoValue (t : Int) (h : 0≤t) : P 2 t=if t%2=0 then 1 else 0 := by
  refine descend 2 (by decide) (fun i => P 2 i=if i%2=0 then 1 else 0) ?_ t h
  intro i v ih
  by_cases z : i<2
  · have : i=0 ∨ i=1 := by omega
    rcases this with rfl|rfl <;> decide
  have a := Pstep 1 (by decide) i
  change P 2 i=unit i+P 2 (i-2) at a
  have e := ih (by omega)
  change P 2 (i-2)=_ at e
  rw [a,e,unit,ite_eq_right (by omega)];split <;> split <;> omega

theorem pThreeBound (t : Int) (h : 0≤t) : t/6≤P 3 t := by
  refine descend 6 (by decide) (fun i => i/6≤P 3 i) ?_ t h
  intro i v ih
  by_cases z : i<6
  · have := Ppos 3 i;omega
  have a (x : Int) : P 3 x=P 2 x+P 3 (x-3) := Pstep 2 (by decide) _
  have e := ih (by omega)
  change (i-6)/6≤P 3 (i-6) at e
  rw [a i,a (i-3),show i-3-3=i-6 by omega,pTwoValue _ (by omega),pTwoValue _ (by omega)]
  split <;> split <;> omega

theorem pFourBound (t : Int) (h : 4≤t) : t/6+(t-4)/6≤P 4 t := by
  have a := pThreeBound t (by omega)
  have b := pThreeBound (t-4) (by omega)
  have e (x : Int) : P 4 x=P 3 x+P 4 (x-4) := Pstep 3 (by decide) _
  have c := Ppos 4 (t-4-4)
  rw [e t,e (t-4)];omega

theorem thinForm (m : Nat) (h : 1≤m) (n : Int) :
    boundary m n=d (m+1) (n-m)-thin (m+1) (n-m-m-1)+P m (n-m-m-1-5) := by
  have z := Pstep m h (n-m-m-1-5)
  simp only [boundary,d,thin]
  rw [show n-m-((m:Int)+1)=n-m-m-1 by omega,
      show n-m-2*((m:Int)+1)-5=n-m-m-1-5-↑(m+1:Nat) by omega]
  omega

theorem thinExtra (r : Nat) (h : 1≤r) (t : Int) :
    extra (r+1) t=d (r+1) t-thin (r+1) t+P r (t-5) := by
  have a := Pstep r h (t-5)
  unfold extra d thin
  rw [show t-↑(r+1:Nat)-5=t-5-↑(r+1:Nat) by omega];omega

theorem extraForm (m : Nat) (h : 1≤m) (n : Int) :
    boundary m n=d m (n-m)+extra (m+1) (n-m-m-1) := by
  rw [thinForm _ h,thinExtra _ h,dStep m h,show n-m-↑(m+1:Nat)=n-m-m-1 by omega];omega

theorem boundaryTwo (n : Int) (h : 130≤n) : -1≤boundary 2 n := by
  rw [thinForm 2 (by decide),thinThree,unit,ite_eq_right (by omega)]
  have a := dThreeBound (n-2);have b := Ppos 2 (n-2-2-1-5)
  change -1≤d 3 (n-2)-0+P 2 (n-2-2-1-5)
  omega

theorem boundaryThree (n : Int) (h : 130≤n) : 0≤boundary 3 n := by
  rw [thinForm 3 (by decide)]
  change 0≤d 4 (n-3)-thin 4 (n-3-3-1)+P 3 (n-3-3-1-5)
  have a := dFourBound (n-3) (by omega);have b := pThreeBound (n-3-3-1-5) (by omega)
  rw [thinFour _ (by omega)];split <;> omega

theorem boundaryFour (n : Int) (h : 130≤n) : 0≤boundary 4 n := by
  rw [thinForm 4 (by decide)]
  change 0≤d 5 (n-4)-thin 5 (n-4-4-1)+P 4 (n-4-4-1-5)
  have a := dFive (n-4) (by omega);have b := pFourBound (n-4-4-1-5) (by omega)
  have c := thinFive (n-4-4-1) (by omega)
  omega

theorem extraFiveBound (t : Int) (h : 20≤t) : 2≤extra 5 t := by
  rw [thinExtra 4 (by decide)]
  change 2≤d 5 t-thin 5 t+P 4 (t-5)
  have a := dFiveStrict t (by omega);have b := pFourBound (t-5) (by omega)
  have c := thinFive t (by omega)
  omega
#print axioms boundaryTwo
#print axioms boundaryThree
#print axioms boundaryFour
#print axioms extraFiveBound
