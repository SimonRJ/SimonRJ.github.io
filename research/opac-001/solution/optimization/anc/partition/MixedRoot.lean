import MixedResidue

/-! Evaluation of both dissection identities at a primitive root of unity.
The integer vector formulas hold before evaluation. The commutative ring
calculation only needs the cyclotomic relation. In a field this follows
from z^p=1 and z≠1. The left side then sums z^(rank λ), including negative
ranks, over the literal partition enumeration. -/
namespace OPAC.Dissect
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section

namespace Root
variable {R : Type u} [CommRing R]
def dot (z : R) (v : Int → Int) : List Nat → R
| [] => 0
| a::l => (v a : R)*z^a + dot z v l

def ev (p : Nat) (z : R) (v : Int → Int) := dot z v (List.range p)

theorem dotExt (z : R) (v w : Int → Int) (l : List Nat)
    (h : ∀ i ∈ l, v i=w i) : dot z v l=dot z w l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [dot,dot,h a (by simp),ih (fun i u => h i (by simp [u]))]

theorem evExt (p : Nat) (z : R) (v w : Int → Int)
    (h : ∀ i : Fin p, v i.val=w i.val) : ev p z v=ev p z w :=
  dotExt _ _ _ _ (fun i u => h ⟨i,List.mem_range.mp u⟩)

theorem evAdd (p : Nat) (z : R) (v w : Int → Int) :
    ev p z (fun i => v i + w i) = ev p z v+ev p z w := by
  unfold ev
  induction List.range p with
  | nil => simp [dot,Semiring.add_zero]
  | cons a l ih => simp only [dot,ih,Ring.intCast_add];grind

theorem evSub (p : Nat) (z : R) (v w : Int → Int) :
    ev p z (fun i => v i - w i) = ev p z v-ev p z w := by
  unfold ev
  induction List.range p with
  | nil => simp only [dot];grind
  | cons a l ih => simp only [dot,ih,Ring.intCast_sub];grind

theorem evMul (p : Nat) (z : R) (v : Int → Int) (a : Int) :
    ev p z (fun i => v i*a) = ev p z v*(a:R) := by
  unfold ev
  induction List.range p with
  | nil => simp only [dot,Semiring.zero_mul]
  | cons a l ih => simp only [dot,ih,Ring.intCast_mul];grind

theorem evTwo (p : Nat) (z : R) (v : Int → Int) :
    ev p z (fun i => 2*v i) = 2*ev p z v := by
  unfold ev
  induction List.range p with
  | nil => simp only [dot,Semiring.mul_zero]
  | cons a l ih => simp only [dot,ih,Ring.intCast_mul];grind

theorem evDiff (p : Nat) (z : R) (v : Int → Int)
    (h : ev p z (fun _ => 1)=0) : ev p z (fun i => v i-v 0)=ev p z v := by
  have e := evMul p z (fun _ => 1) (v 0)
  simp only [Int.one_mul,h,Semiring.zero_mul] at e
  rw [evSub,e]
  grind

theorem geom5 (z : R) : ev 5 z (fun _ => 1)=1+z+z^2+z^3+z^4 := by
  rw [ev,show List.range 5=[0,1,2,3,4] by decide]
  simp only [dot,Ring.intCast_one]
  grind

theorem geom7 (z : R) : ev 7 z (fun _ => 1)=1+z+z^2+z^3+z^4+z^5+z^6 := by
  rw [ev,show List.range 7=[0,1,2,3,4,5,6] by decide]
  simp only [dot,Ring.intCast_one]
  grind

theorem basis5 (z : R) (h : 1+z+z^2+z^3+z^4=0) :
    ev 5 z (U 5)=1 ∧ ev 5 z (C 5 1)=z+z^4 ∧
    ev 5 z (Z 5 2 2)=(z^2-z^3)^2 ∧ ev 5 z (Z 5 1 2)=(z-z^4)*(z^2-z^3) := by
  rw [ev,ev,ev,ev,show List.range 5=[0,1,2,3,4] by decide]
  simp [dot,U,C,Z,diff,e,c,d,dd,Ring.intCast_neg]
  grind

theorem basis7 (z : R) (h : 1+z+z^2+z^3+z^4+z^5+z^6=0) :
    ev 7 z (U 7)=1 ∧ ev 7 z (C 7 1)=z+z^6 ∧
    ev 7 z (C 7 2)=z^2+z^5 ∧ ev 7 z (C 7 3)=z^3+z^4 := by
  rw [ev,ev,ev,ev,show List.range 7=[0,1,2,3,4,5,6] by decide]
  simp [dot,U,C,diff,e,c,Ring.intCast_neg]
  grind

theorem ring5 (z : R) (h : 1+z+z^2+z^3+z^4=0) (n : Nat) :
    ev 5 z (rankCount 5 n) =
      (B 5 1 1 2 (2*n) : R) + (z^2-z^3)^2*(mockSeries 5 1 true (2*n) : R) +
      (A 5 1 (2*n-2) : R) + (z+z^4)*(A 5 2 (2*n-4) : R) -
      (z+z^4)*(B 5 2 2 1 (2*n-6) : R) + (z-z^4)*(z^2-z^3)*(mockSeries 5 2 true (2*n+4) : R) := by
  obtain ⟨u,c1,d2,d12⟩ := basis5 z h
  rw [←evDiff _ _ _ ((geom5 z).trans h)]
  let v := fun i => U 5 i*B 5 1 1 2 (2*n) + Z 5 2 2 i*mockSeries 5 1 true (2*n) +
    U 5 i*A 5 1 (2*n-2) + C 5 1 i*A 5 2 (2*n-4) -
    C 5 1 i*B 5 2 2 1 (2*n-6) + Z 5 1 2 i*mockSeries 5 2 true (2*n+4)
  rw [evExt 5 z _ v (fullDissection5 n)]
  simp only [v,evAdd,evSub,evMul,u,c1,d2,d12,Semiring.one_mul]

theorem ring7 (z : R) (h : 1+z+z^2+z^3+z^4+z^5+z^6=0) (n : Nat) :
    ev 7 z (rankCount 7 n) =
      (z+z^6-1)*(B 7 1 2 3 (2*n) : R) +
      (2-(z+z^6))*(mockSeries 7 1 false (2*n) : R) +
      (A 7 1 (2*n-2) : R) + (z+z^6)*(B 7 3 1 2 (2*n-4) : R) +
      (z+z^6-(z^2+z^5))*(mockSeries 7 3 true (2*n+10) : R) +
      (1+(z^2+z^5))*(A 7 2 (2*n-6) : R) - (z^2+z^5)*(A 7 3 (2*n-8) : R) -
      (1+(z^3+z^4))*(B 7 2 3 1 (2*n-12) : R) +
      (z^2+z^5-(z^3+z^4))*(mockSeries 7 2 true (2*n+2) : R) := by
  obtain ⟨u,c1,c2,c3⟩ := basis7 z h
  rw [←evDiff _ _ _ ((geom7 z).trans h)]
  let v := fun i => (C 7 1 i-U 7 i)*B 7 1 2 3 (2*n) +
      (2*U 7 i-C 7 1 i)*mockSeries 7 1 false (2*n) +
      U 7 i*A 7 1 (2*n-2) + C 7 1 i*B 7 3 1 2 (2*n-4) +
      (C 7 1 i-C 7 2 i)*mockSeries 7 3 true (2*n+10) +
      (U 7 i+C 7 2 i)*A 7 2 (2*n-6) - C 7 2 i*A 7 3 (2*n-8) -
      (U 7 i+C 7 3 i)*B 7 2 3 1 (2*n-12) +
      (C 7 2 i-C 7 3 i)*mockSeries 7 2 true (2*n+2)
  rw [evExt 7 z _ v (fullDissection7 n)]
  simp only [v,evAdd,evSub,evMul,evTwo,u,c1,c2,c3,Semiring.one_mul,Semiring.mul_one]

theorem dotZero (z : R) (l : List Nat) : dot z (fun _ => 0) l=0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [dot,Ring.intCast_zero,Semiring.zero_mul,ih,Semiring.add_zero]

theorem dotOne (z : R) (a : Int) (l : List Nat) (h : l.Nodup) (ha : 0≤a) (u : a.toNat ∈ l) :
    dot z (fun i => if a=i then 1 else 0) l=z^a.toNat := by
  induction l with
  | nil => simp at u
  | cons b l ih =>
    obtain ⟨v,w⟩ := List.nodup_cons.mp h
    rw [dot]
    by_cases q : a=b
    · have t : a.toNat=b := by omega
      have y : dot z (fun i => if a=i then 1 else 0) l=0 := by
        rw [←dotZero z l]
        apply dotExt
        intro i e
        rw [ite_eq_right (by intro g;rw [show b=i by omega] at v;exact v e)]
      rw [y,ite_eq_left q,t,Ring.intCast_one,Semiring.one_mul,Semiring.add_zero]
    · rw [ite_eq_right q,ih w ((List.mem_cons.mp u).resolve_left (by omega)),Ring.intCast_zero,
        Semiring.zero_mul,Semiring.add_comm,Semiring.add_zero]
end Root

section
variable {R : Type u} [Field R]
namespace Root

theorem nonzero {p : Nat} (hp : 0<p) {z : R} (a : z^p=1) : z≠0 := by
  intro u
  cases p with
  | zero => omega
  | succ p =>
    rw [Semiring.pow_succ,u,Semiring.mul_zero] at a
    exact Field.zero_ne_one a

theorem powerPeriod {p : Nat} (hp : 0<p) {z : R} (a : z^p=1) (k : Int) :
    z^((p:Int)*k)=1 := by
  have pos (n : Nat) : z^((p:Int)*n)=1 := by
    induction n with
    | zero => simp [Field.zpow_zero]
    | succ n ih =>
      rw [Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one,
        Field.zpow_add (nonzero hp a),ih,Field.zpow_natCast,a,Semiring.mul_one]
  cases k with
  | ofNat n => exact pos n
  | negSucc n =>
    rw [show Int.negSucc n= -↑(n+1:Nat) by omega,Int.mul_neg,Field.zpow_neg,pos,Field.inv_one]

theorem powerRank {p : Nat} (hp : 0<p) {z : R} (a : z^p=1) (m : Int) :
    z^((m%(p:Int)).toNat)=z^m := by
  have l := Int.emod_nonneg m (by omega : (p:Int)≠0)
  have h : z^(m%(p:Int)+(p:Int)*(m/(p:Int)))=z^m := by rw [Int.emod_add_mul_ediv]
  rw [Field.zpow_add (nonzero hp a),powerPeriod hp a,Semiring.mul_one] at h
  rw [←Field.zpow_natCast,Int.toNat_of_nonneg l,h]

def sumRank (z : R) (l : List Shape) := l.foldr (fun x v => z^(rank x)+v) 0

theorem evalList {p : Nat} (hp : 0<p) {z : R} (a : z^p=1) (l : List Shape) :
    ev p z (fun i => total l (fun x => if rank x%p=i then 1 else 0))=sumRank z l := by
  induction l with
  | nil => exact dotZero z _
  | cons x l ih =>
    have u : ev p z (fun i => if rank x%p=i then 1 else 0)=z^(rank x) := by
      have v := Int.emod_nonneg (rank x) (by omega : (p:Int)≠0)
      have w := Int.emod_lt_of_pos (rank x) (by omega : 0<(p:Int))
      exact (dotOne z _ _ List.nodup_range v (List.mem_range.mpr (by omega))).trans (powerRank hp a _)
    simp only [total,List.map_cons,List.sum_cons,evAdd,u] at ih ⊢
    rw [ih]
    rfl

theorem geomRel5 (z : R) (a : z^(5:Nat)=1) (b : z≠1) : 1+z+z^2+z^3+z^4=0 := by
  have t : (1+z+z^2+z^3+z^4)*(z-1)=0 := by grind
  exact (Field.of_mul_eq_zero t).resolve_right (by grind)

theorem geomRel7 (z : R) (a : z^(7:Nat)=1) (b : z≠1) :
    1+z+z^2+z^3+z^4+z^5+z^6=0 := by
  have t : (1+z+z^2+z^3+z^4+z^5+z^6)*(z-1)=0 := by grind
  exact (Field.of_mul_eq_zero t).resolve_right (by grind)
end Root

def rootCoefficient (z : R) (n : Nat) := Root.sumRank z (Pick.unique (OPAC.parts n))
def rootC (z : R) (i : Int) := z^i+z^(-i)
def rootD (z : R) (i : Int) := z^i-z^(-i)

theorem rootRank {p : Nat} (hp : 0<p) {z : R} (a : z^p=1) (n : Nat) :
    rootCoefficient z n = Root.ev p z (rankCount p n) := by
  have h : rankCount p n = fun i => total (Pick.unique (OPAC.parts n))
      (fun x => if rank x%p=i then 1 else 0) := funext (fun i => rankCountTotal _ i n)
  rw [h,Root.evalList hp a];rfl

/-- Five-dissection of the actual sum of z to the Dyson rank. -/
theorem rootDissection5 (z : R) (a : z^(5:Nat)=1) (b : z≠1) (n : Nat) :
    rootCoefficient z n =
      (B 5 1 1 2 (2*n) : R) + (rootD z 2)^2*(mockSeries 5 1 true (2*n) : R) +
      (A 5 1 (2*n-2) : R) + rootC z 1*(A 5 2 (2*n-4) : R) -
      rootC z 1*(B 5 2 2 1 (2*n-6) : R) +
      rootD z 1*rootD z 2*(mockSeries 5 2 true (2*n+4) : R) := by
  have p := Root.powerRank (by decide : 0<5) a
  have c : rootC z 1=z+z^(4:Nat) := by
    rw [rootC,Field.zpow_one,←p (-1)];rfl
  have d : rootD z 1=z-z^(4:Nat) := by
    rw [rootD,Field.zpow_one,←p (-1)];rfl
  have g : rootD z 2=z^(2:Nat)-z^(3:Nat) := by
    rw [rootD,←p (-2),←p 2];rfl
  rw [rootRank (by decide : 0<5) a,show ((5:Nat):Int)=5 by decide,Root.ring5 z (Root.geomRel5 z a b),c,d,g]

/-- Seven-dissection of the actual sum of z to the Dyson rank. -/
theorem rootDissection7 (z : R) (a : z^(7:Nat)=1) (b : z≠1) (n : Nat) :
    rootCoefficient z n =
      (rootC z 1-1)*(B 7 1 2 3 (2*n) : R) +
      (2-rootC z 1)*(mockSeries 7 1 false (2*n) : R) +
      (A 7 1 (2*n-2) : R) + rootC z 1*(B 7 3 1 2 (2*n-4) : R) +
      (rootC z 1-rootC z 2)*(mockSeries 7 3 true (2*n+10) : R) +
      (1+rootC z 2)*(A 7 2 (2*n-6) : R) - rootC z 2*(A 7 3 (2*n-8) : R) -
      (1+rootC z 3)*(B 7 2 3 1 (2*n-12) : R) +
      (rootC z 2-rootC z 3)*(mockSeries 7 2 true (2*n+2) : R) := by
  have p := Root.powerRank (by decide : 0<7) a
  have c : rootC z 1=z+z^(6:Nat) := by
    rw [rootC,Field.zpow_one,←p (-1)];rfl
  have d : rootC z 2=z^(2:Nat)+z^(5:Nat) := by
    rw [rootC,←p (-2),←p 2];rfl
  have g : rootC z 3=z^(3:Nat)+z^(4:Nat) := by
    rw [rootC,←p (-3),←p 3];rfl
  rw [rootRank (by decide : 0<7) a,show ((7:Nat):Int)=7 by decide,Root.ring7 z (Root.geomRel7 z a b),c,d,g]

#print axioms Root.ring5
#print axioms Root.ring7
#print axioms rootRank
#print axioms rootDissection5
#print axioms rootDissection7
end
end
end OPAC.Dissect
