import CrankSeriesAlgebra

/-!
First differences of partitions with parts in [2,r]. This proves the
bounds of Ji and Zang, Theorem 3.1, by the length-12 difference law for
r=4. The strict estimate for r≥7 holds throughout n≥r+2.
-/
namespace OPAC.Crank.JZ

def d (r : Nat) (n : Int) := P r n - P r (n-1)

theorem dNegative (r : Nat) (n : Int) (h : n<0) : d r n=0 := by
  rw [d,Plow r n h,Plow r _ (by omega),Int.sub_zero]

theorem dStep (r : Nat) (h : 1≤r) (n : Int) :
    d (r+1) n=d r n+d (r+1) (n-↑(r+1:Nat)) := by
  unfold d
  rw [Pstep r h n,Pstep r h (n-1),show n-1-↑(r+1:Nat)=n-↑(r+1:Nat)-1 by omega]
  omega

theorem dZero (r : Nat) : d r 0=1 := by
  induction r with
  | zero => decide
  | succ r ih =>
    cases r with
    | zero => decide
    | succ r => rw [dStep _ (by omega),ih,dNegative _ _ (by omega),Int.add_zero]

theorem dOne (r : Nat) : d r 1= -1 := by
  induction r with
  | zero => decide
  | succ r ih =>
    cases r with
    | zero => decide
    | succ r => rw [dStep _ (by omega),ih,dNegative _ _ (by omega),Int.add_zero]

theorem descend (k : Nat) (h : 0<k) (p : Int → Prop)
    (step : ∀ n : Int, 0≤n → (k≤n → p (n-k)) → p n) (n : Int) (u : 0≤n) : p n := by
  suffices g : ∀ t : Nat, ∀ x : Int, 0≤x → x<t → p x from g (n.toNat+1) n u (by omega)
  intro t
  induction t with
  | zero => intros;omega
  | succ t ih =>
    intro x v y
    apply step x v
    intro a;exact ih _ (by omega) (by omega)

theorem dTwo (n : Int) (h : 0≤n) : d 2 n=if n%2=0 then 1 else -1 := by
  refine descend 2 (by decide) (fun i => d 2 i=if i%2=0 then 1 else -1) ?_ n h
  intro i a ih
  by_cases p : i<2
  · have : i=0 ∨ i=1 := by omega
    rcases this with rfl|rfl <;> decide
  have z : d 1 i=0 := by
    simp [d,P,block,unit,show i≠0 by omega,show i-1≠0 by omega]
  rw [dStep 1 (by decide),z,Int.zero_add]
  have q : d 2 (i-2)=_ := ih (by omega)
  change d 2 (i-2)=_
  rw [q];split <;> split <;> omega

theorem dThree (n : Int) (h : 0≤n) :
    d 3 n=if n%6=0 ∨ n%6=2 then 1 else if n%6=1 then -1 else 0 := by
  refine descend 6 (by decide)
    (fun i => d 3 i=if i%6=0 ∨ i%6=2 then 1 else if i%6=1 then -1 else 0) ?_ n h
  intro i a ih
  by_cases p : i<6
  · have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  rw [dStep 2 (by decide) i, show i-↑(2+1:Nat)=i-3 by omega, dStep 2 (by decide) (i-3),show i-3-↑(2+1:Nat)=i-6 by omega,
      dTwo i a,dTwo _ (by omega),show d 3 (i-6)=_ from ih (by omega)]
  repeat' split
  all_goals omega

def fourValue (n : Int) :=
  if n%2=0 then 2*(n/12)+(if n%12<6 then 1 else 2)
  else if n%12=3 then -(n/12) else -((n+11)/12)

set_option maxHeartbeats 1500000 in
theorem dFour (n : Int) (h : 0≤n) : d 4 n=fourValue n := by
  refine descend 4 (by decide) (fun i => d 4 i=fourValue i) ?_ n h
  intro i a ih
  by_cases p : i<4
  · have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> decide
  rw [dStep 3 (by decide) i,dThree i a,show d 4 (i-↑(3+1:Nat))=_ from ih (by omega)]
  unfold fourValue
  repeat' split
  all_goals omega

theorem dTwoBound (n : Int) : -1≤d 2 n := by
  by_cases h : n<0
  · rw [dNegative _ _ h];decide
  rw [dTwo _ (by omega)];split <;> omega

theorem dThreeBound (n : Int) : -1≤d 3 n := by
  by_cases h : n<0
  · rw [dNegative _ _ h];decide
  rw [dThree _ (by omega)];repeat' split
  all_goals omega

theorem dFourBound (n : Int) (h : 0≤n) : -((n+11)/12)≤d 4 n := by
  rw [dFour n h];unfold fourValue;repeat' split
  all_goals omega

theorem dFourEven (n : Int) (h : 0≤n) (e : n%2=0) : 1≤d 4 n := by
  rw [dFour n h,fourValue,ite_eq_left e];split <;> omega

theorem dFourPair (n : Int) (h : 14≤n) : 1≤d 4 n+d 4 (n-5) := by
  rw [dFour _ (by omega),dFour _ (by omega)]
  unfold fourValue
  repeat' split
  all_goals omega


-- The first fourteen values close the induction for r=5.
set_option maxHeartbeats 3000000 in
theorem fiveSmall : ∀ i : Fin 14, 2≤i.val → 0≤d 5 i.val := by decide +kernel

theorem dFive (n : Int) (h : 2≤n) : 0≤d 5 n := by
  refine descend 10 (by decide) (fun i => 2≤i → 0≤d 5 i) ?_ n (by omega) h
  intro i hi ih u
  by_cases a : i<14
  · have g := fiveSmall ⟨i.toNat,by omega⟩ (by simp;omega)
    simpa [Int.toNat_of_nonneg hi] using g
  have y := ih (by omega) (by omega)
  have z := dFourPair i (by omega)
  rw [dStep 4 (by decide),show i-↑(4+1:Nat)=i-5 by omega,dStep 4 (by decide) (i-5),
      show i-5-↑(4+1:Nat)=i-10 by omega]
  change 0≤d 4 i+(d 4 (i-5)+d 5 (i-10))
  change 0≤d 5 (i-10) at y
  omega

theorem dFiveStrict (n : Int) (h : 14≤n) : 1≤d 5 n := by
  have y := dFive (n-10) (by omega)
  have z := dFourPair n h
  rw [dStep 4 (by decide),show n-↑(4+1:Nat)=n-5 by omega,dStep 4 (by decide) (n-5),
      show n-5-↑(4+1:Nat)=n-10 by omega]
  change 1≤d 4 n+(d 4 (n-5)+d 5 (n-10))
  omega

set_option maxHeartbeats 8000000 in
theorem sixSmall : ∀ i : Fin 20, 2≤i.val → i.val≠7 → i.val≠13 → 0≤d 6 i.val := by
  decide +kernel

theorem dSix (n : Int) (h : 2≤n) (a : n≠7) (b : n≠13) : 0≤d 6 n := by
  refine descend 6 (by decide) (fun i => 2≤i → i≠7 → i≠13 → 0≤d 6 i) ?_ n (by omega) h a b
  intro i hi ih u v w
  by_cases t : i<20
  · have g := sixSmall ⟨i.toNat,by omega⟩ (by simp;omega) (by simp;omega) (by simp;omega)
    simpa [Int.toNat_of_nonneg hi] using g
  have y := ih (by omega) (by omega) (by omega) (by omega)
  have z := dFiveStrict i (by omega)
  rw [dStep 5 (by decide),show i-↑(5+1:Nat)=i-6 by omega]
  change 0≤d 5 i+d 6 (i-6)
  change 0≤d 6 (i-6) at y
  omega

theorem dSixStrict (n : Int) (h : 20≤n) : 1≤d 6 n := by
  have y := dSix (n-6) (by omega) (by omega) (by omega)
  have z := dFiveStrict n (by omega)
  rw [dStep 5 (by decide),show n-↑(5+1:Nat)=n-6 by omega]
  change 1≤d 5 n+d 6 (n-6)
  omega

theorem dSixBad : d 6 7= -1 ∧ d 6 13= -1 := by decide +kernel

set_option maxHeartbeats 10000000 in
theorem sevenSmall : ∀ i : Fin 20, 2≤i.val → (if 8≤i.val then 1 else 0)≤d 7 i.val := by
  decide +kernel

theorem dSeven (n : Int) (h : 2≤n) : (if 8≤n then 1 else 0)≤d 7 n := by
  refine descend 7 (by decide) (fun i => 2≤i → (if 8≤i then 1 else 0)≤d 7 i) ?_ n (by omega) h
  intro i hi ih u
  by_cases t : i<20
  · have g := sevenSmall ⟨i.toNat,by omega⟩ (by simp;omega)
    simp [Int.toNat_of_nonneg hi] at g
    split at g <;> split <;> omega
  have y := ih (by omega) (by omega)
  have z := dSixStrict i (by omega)
  rw [dStep 6 (by decide),show i-↑(6+1:Nat)=i-7 by omega]
  change (if 8≤i then 1 else 0)≤d 6 i+d 7 (i-7)
  change (if 8≤i-7 then 1 else 0)≤d 7 (i-7) at y
  split at y <;> split <;> omega

theorem dAll (r : Nat) (hr : 7≤r) (n : Int) (h : 2≤n) :
    0≤d r n ∧ ((r:Int)+2≤n → 1≤d r n) := by
  induction r generalizing n with
  | zero => omega
  | succ r ih =>
    by_cases e : r+1=7
    · rw [e]
      have q := dSeven n h
      split at q <;> omega
    have vr : 7≤r := by omega
    refine descend (r+1) (by omega) (fun i =>
      2≤i → 0≤d (r+1) i ∧ ((↑(r+1:Nat):Int)+2≤i → 1≤d (r+1) i)) ?_ n (by omega) h
    intro i v ig u
    rw [dStep r (by omega)]
    have a := ih vr i u
    by_cases e : i-↑(r+1:Nat)<0
    · rw [dNegative _ _ e];omega
    by_cases z : i-↑(r+1:Nat)=0
    · rw [z,dZero];omega
    by_cases b : i-↑(r+1:Nat)=1
    · rw [b,dOne];omega
    have g := ig (by omega) (by omega)
    omega

theorem dMany (r : Nat) (hr : 7≤r) (n : Int) (h : 2≤n) : 0≤d r n := (dAll r hr n h).1

theorem dStrict (r : Nat) (hr : 7≤r) (n : Int) (h : (r:Int)+2≤n) :
    1≤d r n := (dAll r hr n (by omega)).2 h

#print axioms dFour
#print axioms dFive
#print axioms dSix
#print axioms dMany
#print axioms dStrict
end OPAC.Crank.JZ
