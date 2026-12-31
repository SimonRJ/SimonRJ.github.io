import CoreDoubled
namespace OPAC.Crank.Op
open Dissect (sigma)
noncomputable section

/-- Add and subtract the two lifts of each residue modulo five.
Twisting the difference makes that component periodic modulo five too. -/
def plus5 (f : S) : S := fun n i => f n i + f n (i-5)
def twist (f : S) : S := fun n i => sigma i*f n i
def minus5 (f : S) := twist (atom 5 0 f)

theorem plusLow {f : S} (h : low f) : low (plus5 f) := by
  intro n u i
  simp [plus5,h n u]
theorem minusLow {f : S} (h : low f) : low (minus5 f) := by
  intro n u i
  simp [minus5,twist,atom,h n u]
theorem plusPer {f : S} (h : periodic 10 f) : periodic 5 (plus5 f) := by
  intro n i
  unfold plus5
  rw [show i-5-5=i-10 by omega,h]
  omega
theorem minusPer {f : S} (h : periodic 10 f) : periodic 5 (minus5 f) := by
  intro n i
  have s : sigma (i-5)= -sigma i := by unfold sigma;split <;> split <;> omega
  simp only [minus5,twist,atom,Int.sub_zero,s,show i-5-5=i-10 by omega,h _ _]
  grind

theorem plusAtom (z q : Int) (f : S) : plus5 (atom z q f)=atom z q (plus5 f) := by
  funext n i
  simp only [plus5,atom,show i-5-z=i-z-5 by omega]
  omega
theorem plusProd (z : Int) (k : Nat) (f : S) : plus5 (E z k f)=E z k (plus5 f) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [E,E,plusAtom,ih]

theorem plusGenerating (k : Nat) :
    agree k (E 1 k (E (-1) k (plus5 (C 10 k)))) (E 0 k (plus5 (root 10))) := by
  rw [←plusProd,←plusProd,←plusProd]
  intro n le i
  simp only [plus5,generating 10 k n le]

theorem twistAtom {z : Int} (h : z%2=0) (q : Int) (f : S) :
    twist (atom z q f)=atom z q (twist f) := by
  funext n i
  have e : sigma (i-z)=sigma i := by unfold sigma;split <;> split <;> omega
  simp only [twist,atom,e,Int.mul_sub]
theorem twistD {z : Int} (h : z%2=0) (k : Nat) (f : S) :
    twist (D z k f)=D z k (twist f) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [D,D,twistAtom h,ih]
theorem twistZero (k : Nat) (f : S) : twist (E 0 k f)=E 0 k (twist f) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [E,E,twistAtom (by decide),ih]

theorem oddAtom {z : Int} (h : z%2=1) (q : Int) (f : S) :
    atom z q (twist (atom z q f)) = twist (atom (2*z) (2*q) f) := by
  funext n i
  have e : sigma (i-z)= -sigma i := by unfold sigma;split <;> split <;> omega
  simp only [twist,atom,e,Int.mul_sub,Int.neg_mul,show i-z-z=i-2*z by omega,
    show n-q-q=n-2*q by omega]
  omega

theorem oddProd {z : Int} (h : z%2=1) (k : Nat) (f : S) :
    E z k (twist (E z k f)) = twist (D (2*z) k f) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [E,E,swapAtom,oddAtom h,swapAtom,ih,D,Dswap]

theorem minusGenerating (k : Nat) :
    agree k (D 2 k (D (-2) k (minus5 (C 10 k)))) (K 1 k (minus5 (root 10))) := by
  have a : agree k (minus5 (E 1 k (E (-1) k (C 10 k)))) (minus5 (E 0 k (root 10))) := by
    intro n le i
    simp only [minus5,twist,atom,Int.sub_zero,generating 10 k n le]
  have b := (a.prod (-1) k).prod 1 k
  unfold minus5 at b
  rw [swapAtom,swapAtom,swapE 1 (-1) k k (atom 5 0 (C 10 k)),oddProd (by decide : (-1:Int)%2=1),
    DEswap,oddProd (by decide : (1:Int)%2=1),twistD (by decide),twistD (by decide),
    swapAtom,twistZero,swapE (-1) 0,swapE 1 0] at b
  exact b

#print axioms plusGenerating
#print axioms minusGenerating
end
end OPAC.Crank.Op
