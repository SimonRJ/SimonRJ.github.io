import CrankMiddle
import CrankUniform
/-! From the single large drop to the centre coefficient. -/
namespace OPAC.Crank.Tail
open Fibre
noncomputable section
variable {X : Type} {A : World X} {h b n p : Nat}

theorem later (b : Int) (pb : 0<b)
    (d : ∀ m : Int, 2≤m → A.n (m+b)≤A.n m) (h : Nat) (k : Nat)
    (j : Int) (u : 2≤j+h*b) :
    coeff A h b (j+k*Fibre.width h b) ≤ coeff A h b j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have t := recursion A h b pb (j+k*Fibre.width h b)
    have e := Int.mul_nonneg (Int.natCast_nonneg k) (Int.le_of_lt (widthPos h pb))
    have g := d (j+k*Fibre.width h b+h*b) (by omega)
    rw [Int.natCast_succ,Int.add_mul,Int.one_mul,←Int.add_assoc]
    omega

theorem rightSide (b : Int) (pb : 0<b)
    (d : ∀ m : Int, 2≤m → A.n (m+b)≤A.n m) (h : Nat)
    (j : Int) (u : 2≤j+h*b) : 0≤coeff A h b j := by
  obtain ⟨r,g⟩ := shapeBound A
  have t := later b pb d h (r+1) j u
  have q := Int.mul_nonneg (Int.natCast_nonneg (r+1))
    (show 0≤Fibre.width h b-1 by have := widthPos h pb;omega)
  rw [Int.mul_sub,Int.mul_one] at q
  rw [coeffZero _ _ _ pb _ (by intro x; have := g x;omega)] at t
  exact t

theorem nonneg (b : Int) (pb : 0<b)
    (d : ∀ m : Int, 2≤m → A.n (m+b)≤A.n m) (h : Nat)
    (big : 2≤h*b) (f : finite (coeff A h b)) (j : Int) : 0≤coeff A h b j := by
  by_cases l : 2≤j+h*b
  · exact rightSide b pb d h j l
  · rw [←centerSymm _ _ _ pb f (expansion A h b pb) j]
    exact rightSide b pb d h _ (by omega)

theorem rowStart (r : row p b n) : 2≤(↑(p/2:Nat):Int)*b := by
  rcases r with ⟨rfl,rfl|rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;> decide

theorem centreLarge (v : 2≤n) (r : row p b n) (u : 130≤n) (d : Decreasing v) :
    (OPAC.Tail.s n:Int) < coeff (family v p b) (p/2) b 0 := by
  let q := Fibre.width (p/2) b
  let j := (index p b n:Int)*q
  let B := family v p b
  have pb : 0<(b:Int) := by have := r.small;omega
  have a : j+↑(p/2:Nat)*b=chosen p b n := by
    have t : q=(b:Int)*p := by
      have e : 2*↑(p/2:Nat)+1=(p:Int) := by have := r.small;omega
      unfold q Fibre.width;rw [e,Int.mul_comm]
    unfold j chosen start
    rw [t,Int.natCast_add,Int.natCast_mul,Int.natCast_mul,Int.natCast_mul,Int.mul_comm (b:Int) ↑(p/2:Nat),Int.add_comm]
  have g := stepDecreasing v r (by omega) d
  have l := later (A:=B) b pb g (p/2) (index p b n) 0 (by
    rw [Int.zero_add];exact rowStart r)
  rw [Int.zero_add] at l
  change coeff B _ _ j ≤ _ at l
  have b0 := rightSide (A:=B) b pb g (p/2) (j+q) (by
    have t : 0<q := widthPos _ pb
    have z := bounds r u;omega)
  have e := recursion B (p/2) b pb j
  rw [a] at e
  have t := selectedFamily v r u d
  dsimp only at t
  unfold B q at *
  omega

theorem standardUniform (v : 2≤n) (p : Nat) (h : OPAC.Tail.admissible n p) :
    uniformStep (adjusted v p) (Fibre.width (p/2) 1) 1 := by
  have a (s : Bool) (t : Port.good s n) (e : p=Port.modN s) :
      uniformStep (adjusted v p) (Fibre.width (p/2) 1) 1 := by
    subst p
    have w : Fibre.width (Port.modN s/2) 1=(Port.modN s:Int) := by cases s <;> rfl
    rw [w]
    intro i
    have g (j : Int) : num (adjusted v (Port.modN s)).toEnum
        (fun x => (adjusted v (Port.modN s)).wt x%Port.modN s=j%Port.modN s)=mean s n :=
      (Kdist t true j).trans (crankUniform t j)
    exact (g i).trans (g (i+1)).symm
  rcases h with ⟨rfl,q⟩|⟨rfl,q⟩
  · exact a false (by simp [Port.good];omega) rfl
  · exact a true (by simp [Port.good];omega) rfl

#print axioms centreLarge
#print axioms nonneg
#print axioms standardUniform
end
end OPAC.Crank.Tail
