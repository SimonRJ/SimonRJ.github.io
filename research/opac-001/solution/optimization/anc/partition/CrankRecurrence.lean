import CrankShift
import CrankCentre
/-!
Ordinary crank counts and cumulative counts with the conventional
correction at sizes zero and one. Variable m here is nonnegative.
-/
namespace OPAC.Crank.Tail
open Fibre Op
noncomputable section

def M (n m : Int) : Int :=
  if h : 2≤n.toNat then (ordinary h).n m
  else if n=1 then ind (m=1) - ind (m=0) else if n=0 then ind (m=0) else 0

def A (n m : Int) : Int :=
  if h : 2≤n.toNat then num (ordinary h).toEnum (fun x => m≤(ordinary h).wt x)
  else if n=1 then ind (m=1) else if n=0 then ind (m=0) else 0

theorem zeroDegree (z : Int) (k : Nat) {f : S} (l : low f) (i : Int) :
    E z k f 0 i=f 0 i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [E,atom,ih,lowE _ _ l (0-↑(k+1:Nat)) (by omega),Int.sub_zero]

theorem oneDegree (z : Int) (k : Nat) {f : S} (l : low f) (i : Int) :
    E z (k+1) f 1 i=f 1 i-f 0 (i-z) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [E,atom,ih,lowE _ _ l (1-↑(k+1+1:Nat)) (by omega),Int.sub_zero]

theorem cZero (k : Nat) (i : Int) : C 0 k 0 i=ind (i=0) := by
  have t := generating 0 k 0 (by omega) i
  rw [zeroDegree _ _ (lowE _ _ (Clow _ _)),zeroDegree _ _ (Clow _ _),
    zeroDegree _ _ (rootLow _)] at t
  simpa [root,base] using t

theorem cOne (k : Nat) (i : Int) : C 0 (k+1) 1 i=ind (i=1)-ind (i=0)+ind (i= -1) := by
  have t := generating 0 (k+1) 1 (by omega) i
  rw [oneDegree _ _ (lowE _ _ (Clow _ _)),oneDegree _ _ (Clow _ _),
    zeroDegree _ _ (Clow _ _),oneDegree _ _ (rootLow _)] at t
  simp only [cZero,root,base,Int.emod_zero,Int.sub_zero,↓reduceIte,
    show (i-1=0)=(i=1) from propext (by omega),
    show (i- -1=0)=(i= -1) from propext (by omega)] at t
  omega

theorem actual (k : Nat) (n i : Int) (l : n≤k) (u : 0≤i) : C 0 (k+1) n i=M n i := by
  unfold M
  split
  next h =>
    have t := literalDepth 0 (k+1) n.toNat h (by omega) i
    rw [show (n.toNat:Int)=n by omega] at t
    simp only [Int.emod_zero] at t
    exact t
  next h =>
    by_cases e : n=1
    · subst n;rw [ite_eq_left rfl,cOne,no (show i≠ -1 by omega),Int.add_zero]
    rw [ite_eq_right e]
    by_cases q : n=0
    · subst n;rw [ite_eq_left rfl,cZero]
    rw [ite_eq_right q,Clow _ _ n (by omega)]

theorem Mstep (n m : Int) (u : 1≤m) :
    M n m=M (n-1) (m-1)+M (n-m) m-M (n-m-1) (m+1) := by
  have t := coefficientStep n.toNat n m (by omega) u
  dsimp only at t
  rw [actual _ n m (by omega) (by omega),actual _ (n-1) (m-1) (by omega) (by omega),
    actual _ (n-m) m (by omega) (by omega),actual _ (n-m-1) (m+1) (by omega) (by omega)] at t
  exact t

theorem Astep (n m : Int) (u : 0≤m) : A n m-A n (m+1)=M n m := by
  unfold M A
  split
  · unfold World.n num
    rw [←totalSub]
    apply byTerms
    intro x _
    unfold ind;split <;> split <;> split <;> omega
  · unfold ind;grind

theorem Aempty (n m : Int) (v : n<m) : A n m=0 := by
  unfold A
  split
  next h =>
    unfold num
    rw [byTerms _ (g:=fun _ => 0) (by intro x _;apply no;have := topBound h x;omega),
      totalConst,Int.mul_zero]
  next =>
    unfold ind;grind

theorem totalA (n : Int) : A n 0+A n 1=P0 n := by
  unfold A P0
  split
  next h =>
    let B := ordinary h
    rw [ite_eq_right (show ¬n<0 by omega)]
    unfold num
    rw [changeVar B.toEnum B.toEnum B.refl (fun x => ind (1≤B.wt x)),←totalAdd]
    rw [byTerms _ (g:=fun _ => 1) (by
      intro x _
      change ind (0≤B.wt x)+ind (1≤B.wt (B.rev x))=1
      rw [B.flip]
      unfold ind;split <;> split <;> omega),totalConst,Int.mul_one]
    simp [ordinary,OPAC.Tail.partEnum,OPAC.Tail.P]
  next h =>
    by_cases e : n=1
    · subst n;simp [ind];rfl
    by_cases d : n=0
    · subst n;simp [ind];rfl
    rw [ite_eq_right e,ite_eq_right d,ite_eq_right e,ite_eq_right d,ite_eq_left (by omega)];rfl

theorem Ashift (n m : Int) (u : 1≤m) :
    A n m=A (n-1) (m-1)+M (n-m) m := by
  suffices s : ∀ k : Nat, ∀ i : Int, 1≤i → n<i+k →
      A n i=A (n-1) (i-1)+M (n-i) i from s n.toNat m u (by omega)
  intro k
  induction k with
  | zero =>
    intro i a b
    rw [Aempty n i (by omega),Aempty (n-1) (i-1) (by omega),
      ←Astep _ i (by omega),Aempty (n-i) i (by omega),Aempty (n-i) (i+1) (by omega)];rfl
  | succ k ih =>
    intro i a b
    have g := ih (i+1) (by omega) (by omega)
    rw [Int.add_sub_cancel,show n-(i+1)=n-i-1 by omega] at g
    have t := Mstep n i a
    rw [←Astep n i (by omega),←Astep (n-1) (i-1) (by omega),Int.sub_add_cancel] at t
    omega

theorem alternating (n : Int) (j : Nat) :
    A n (j+1)=P0 (n-↑(j+1:Nat))-A (n-↑(j+1:Nat)) (j+2) := by
  induction j generalizing n with
  | zero =>
    have g := Ashift n 1 (by omega)
    have t := totalA (n-1)
    rw [←Astep _ _ (by omega)] at g
    simp only [Int.natCast_zero,Int.natCast_succ,Int.zero_add,Int.sub_self,
      show (1:Int)+1=2 by omega] at g ⊢
    omega
  | succ j ih =>
    have g := Ashift n (↑(j+1:Nat)+1) (by omega)
    rw [Int.add_sub_cancel,Int.natCast_succ,ih (n-1),←Astep _ _ (by omega)] at g
    have e : n-1-↑(j+1:Nat)=n-(↑(j+1:Nat)+1) := by omega
    simp only [Int.natCast_succ] at e g ⊢
    rw [e,show (j:Int)+1+1=(j:Int)+2 by omega,
      show (j:Int)+2+1=j+1+2 by omega] at g
    rw [show (j:Int)+1+1=(j:Int)+2 by omega]
    omega

#print axioms Mstep
#print axioms alternating
end
end OPAC.Crank.Tail
