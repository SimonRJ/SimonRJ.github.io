import DissectBoundaryLow
/-!
Inductive estimates for the residual term in adjacent crank differences.
The two positive thresholds compensate separately for the losses at
t = r+1 and t = r+5 in the passage from r-1 to r.
-/
namespace OPAC.Crank.JZ
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

theorem extraStep (r : Nat) (h : 1≤r) (t : Int) :
    extra (r+1) t=extra r t+extra (r+1) (t-r-1)+d r (t-r-5) := by
  have a (x : Int) : P (r+1) x=P r x+P (r+1) (x-r-1) := by
    rw [Pstep r h x,show x-↑(r+1:Nat)=x-r-1 by omega]
  unfold extra d
  rw [a (t-1),a (t-2),a (t-3),a (t-↑(r+1:Nat)-5)]
  rw [show t-1-r-1=t-r-1-1 by omega,show t-2-r-1=t-r-1-2 by omega,
    show t-3-r-1=t-r-1-3 by omega,show t-↑(r+1:Nat)-5-r-1=t-r-1-↑(r+1:Nat)-5 by omega,
    show t-↑(r+1:Nat)-5=t-r-5-1 by omega]
  omega

theorem extraNeg (r : Nat) (t : Int) (h : t<0) : extra r t=0 := by
  rw [extra,Plow r _ (by omega),Plow r _ (by omega),Plow r _ (by omega),Plow r _ (by omega)]
  rfl

def allowance (t : Int) := if t=1 then (-1:Int) else 0
def floorE (r : Nat) (t : Int) :=
   allowance t + (if r+2≤t then 1 else 0) + (if r+6≤t then 1 else 0)

theorem extraSixSmall : ∀ i : Fin 20, allowance i.val≤extra 6 i.val := by decide +kernel
theorem extraSix (t : Int) (h : 0≤t) :
    allowance t≤extra 6 t ∧ (20≤t → 2≤extra 6 t) := by
  refine descend 6 (by decide) (fun i =>
    allowance i≤extra 6 i ∧ (20≤i → 2≤extra 6 i)) ?_ t h
  intro i l ih
  by_cases e : i<20
  · have a := extraSixSmall ⟨i.toNat,by omega⟩
    simp only [Int.toNat_of_nonneg l] at a
    exact ⟨a,by omega⟩
  have y := (ih (by omega)).1
  change allowance (i-6)≤extra 6 (i-6) at y
  have a := extraFiveBound i (by omega)
  have b := dFive (i-5-5) (by omega)
  have x : extra 6 i=extra 5 i+extra 6 (i-6)+d 5 (i-5-5) := by
    rw [extraStep 5 (by decide),show i-↑(5:Nat)-1=i-6 by omega]
    rfl
  unfold allowance at *
  rw [ite_eq_right (by omega)] at y
  rw [ite_eq_right (by omega)];omega

theorem extraSevenSmall : ∀ i : Fin 26, floorE 7 i.val≤extra 7 i.val := by decide +kernel
theorem extraSeven (t : Int) (h : 0≤t) : floorE 7 t≤extra 7 t := by
  refine descend 7 (by decide) (fun i => floorE 7 i≤extra 7 i) ?_ t h
  intro i l ih
  by_cases e : i<26
  · have a := extraSevenSmall ⟨i.toNat,by omega⟩
    simpa only [Int.toNat_of_nonneg l] using a
  have y := ih (by omega)
  change floorE 7 (i-7)≤extra 7 (i-7) at y
  have a := (extraSix i (by omega)).2 (by omega)
  have b := dSix (i-6-5) (by omega) (by omega) (by omega)
  have x : extra 7 i=extra 6 i+extra 7 (i-7)+d 6 (i-6-5) := by
    rw [extraStep 6 (by decide),show i-↑(6:Nat)-1=i-7 by omega]
    rfl
  unfold floorE allowance at *
  simp only [ite_eq_right (show i-7≠1 by omega)] at y
  (repeat' split at y) <;> (repeat' split) <;> omega

theorem dAllowance (r : Nat) (hr : 7≤r) (t : Int) : allowance t≤d r t := by
  unfold allowance
  split
  · rename_i e;rw [e,dOne];omega
  by_cases a : t<0
  · rw [dNegative _ _ a];omega
  by_cases b : t=0
  · rw [b,dZero];omega
  exact dMany _ hr _ (by omega)

theorem floorShift (r : Nat) (hr : 7≤r) (t : Int) :
    floorE (r+1) t ≤ floorE r t + allowance (t-r-1) + allowance (t-r-5) := by
  unfold floorE allowance
  (repeat' split) <;> omega

theorem extraAll (r : Nat) (hr : 7≤r) (t : Int) : floorE r t≤extra r t := by
  induction r generalizing t with
  | zero => omega
  | succ r ih =>
    by_cases h : t<0
    · rw [extraNeg _ _ h];unfold floorE allowance;(repeat' split) <;> omega
    by_cases s : r+1=7
    · rw [s];exact extraSeven t (by omega)
    have a : 7≤r := by omega
    refine descend (r+1) (by omega) (fun i => floorE (r+1) i≤extra (r+1) i) ?_ t (by omega)
    intro i l ig
    have g : allowance (i-r-1)≤extra (r+1) (i-r-1) := by
      by_cases e : i-r-1<0
      · rw [extraNeg _ _ e];unfold allowance;split <;> omega
      have j := ig (by omega)
      rw [show i-↑(r+1:Nat)=i-r-1 by omega] at j
      unfold floorE at j
      (repeat' split at j) <;> omega
    have d := dAllowance _ a (i-r-5)
    have f := floorShift _ a i
    have b := ih a i
    rw [extraStep r (by omega)];omega

theorem boundaryPos (m : Nat) (n : Int) (lm : 3≤m) (ln : 130≤n) (hi : (m:Int)+2≤n) :
    0≤boundary m n := by
  by_cases a : m=3
  · rw [a];exact boundaryThree _ ln
  by_cases b : m=4
  · rw [b];exact boundaryFour _ ln
  rw [extraForm _ (by omega)]
  by_cases c : m=5
  · subst m
    have u := dFive (n-5) (by omega)
    have w := (extraSix (n-5-5-1) (by omega)).2 (by omega)
    change 0≤d 5 (n-5)+extra 6 (n-5-5-1);omega
  have w := extraAll (m+1) (by omega) (n-m-m-1)
  have v : allowance (n-m-m-1)≤extra (m+1) (n-m-m-1) := by
    unfold floorE at w;(repeat' split at w) <;> omega
  by_cases e : m=6
  · subst m
    have q := dSix (n-6) (by omega) (by omega) (by omega)
    rw [allowance,ite_eq_right (by omega)] at v
    change 0≤extra 7 (n-6-6-1) at v
    change 0≤d 6 (n-6)+extra 7 (n-6-6-1);omega
  obtain ⟨q,k⟩ := dAll m (by omega) (n-m) (by omega)
  unfold allowance at v;split at v <;> omega

#print axioms extraAll
#print axioms boundaryPos
#print axioms boundaryTwo
