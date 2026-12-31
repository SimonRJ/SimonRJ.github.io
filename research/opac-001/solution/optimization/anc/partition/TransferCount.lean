import CountFormula
import CrankUniform
namespace OPAC.Crank
noncomputable section
open Fibre Port
variable {s : Bool} {n : Nat}

theorem flatRank (h : good s n) (r : Bool) :
    flat (balanced s (R h r)) (modN s/2) (mean s n).toNat := by
  intro i
  have z : 0≤mean s n := Int.natCast_nonneg _
  split
  next e =>
    have t := balancedN s (R h r) i
    have y : centre s i=i := by cases s <;> simp [modN,centre] at * <;> omega
    rw [y,Rdist] at t
    rw [t,Int.toNat_of_nonneg z]
  next e =>
    change num _ _=0
    unfold num
    rw [show (0:Int)=total (balanced s (R h r)).all (fun _ => 0) by simp [totalConst]]
    apply byTerms
    intro x _
    apply no
    change centre s ((R h r).wt x)≠i
    cases s <;> simp [modN,centre] at * <;> omega

theorem interCountFromUniform (h : good s n) (r k : Bool) (unif : uniform s n) :
    let w := (mean s n).toNat
    let a := Tail.s n
    let u := (w-a)/2
    Sized (Intertwines h r k) (fac a * 2^u * fac u * (fac w)^(modN s/2)) := by
  obtain ⟨u⟩ := (intertwiners h r k).mpr unif
  let A := balanced s (R h r)
  have z := flatRank h r
  have t := (countIso ((equivIso h r k).f u) (flatLimit z)).byBij (equivIso h r k).symm
  have a : A.s=Tail.s n := by
    cases r
    · exact rankFixed n
    · exact Tail.fixed n (enough h)
  have b : A.n 0=mean s n := by
    have i := z 0
    rw [ite_eq_left (by omega),Int.toNat_of_nonneg (show 0 ≤ mean s n from Int.natCast_nonneg _)] at i
    exact i
  have c : twins A=((mean s n).toNat-Tail.s n)/2 := by
    have y : 0≤A.s := numPos _ _
    have v := A.capacity
    unfold Fibre.twins;rw [a,b];omega
  have d : Fibre.fixed A=Tail.s n := by unfold Fibre.fixed;rw [a];simp
  change Sized _ (reflected A _) at t
  unfold Fibre.reflected at t
  rw [d,c,flatProduct z] at t
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using t
theorem interCount (h : good s n) (r k : Bool) :
    let w := (mean s n).toNat
    let a := Tail.s n
    let u := (w-a)/2
    Sized (Intertwines h r k) (fac a * 2^u * fac u * (fac w)^(modN s/2)) :=
  interCountFromUniform h r k (crankUniform h)
#print axioms interCount
end
end OPAC.Crank
