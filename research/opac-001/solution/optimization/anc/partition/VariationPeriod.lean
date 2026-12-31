import VariationComplete

namespace OPAC.Variation.Perm
open OPAC.Fibre
variable {X : Type} {A : World X} {F : Bij X X} {h a : Nat}

theorem residuePeriod (g : Advance A h a F) {b : Nat}
    (inv : ((b:Int)*a)%modulus h=1%modulus h) (x : X) (k : Nat) :
    Fibre.run F.f x k=x ↔ k%period h=0 := by
  constructor
  · intro z
    have s := powRes g x k
    rw [z,Int.sub_self,Int.zero_emod] at s
    have e : (k:Int)%modulus h=0 := by
      calc
        _ = ((k:Int)*1)%modulus h := by rw [Int.mul_one]
        _ = ((k:Int)*(b*a:Int))%modulus h := by rw [Int.mul_emod,←inv,←Int.mul_emod]
        _ = (((k:Int)*a)*b)%modulus h := by congr 1;grind
        _ = 0 := by rw [Int.mul_emod,←s,Int.zero_mul,Int.zero_emod]
    unfold modulus at e
    rw [←Int.natCast_emod] at e
    omega
  · intro z
    obtain ⟨m,rfl⟩ := Nat.dvd_of_mod_eq_zero z
    clear z
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ,runAdd,ih,g.cycle]

theorem firstPeriod (l : Laws A h F) (x : X) (k : Nat) :
    Fibre.run F.f x k=x ↔ k%period h=0 := by
  have g : Advance A h 1 F := ⟨l.step,l.cycle,l.flip⟩
  exact residuePeriod g (b:=1) rfl x k

theorem otherPeriod (hs : h=2 ∨ h=3 ∨ h=5) (lo : 2≤a) (hi : a≤period h-2)
    (g : Advance A h a F) (x : X) (k : Nat) :
    Fibre.run F.f x k=x ↔ k%period h=0 := by
  obtain ⟨i,d⟩ := inverseStep hs lo hi
  exact residuePeriod g d x k

#print axioms firstPeriod
#print axioms otherPeriod
end OPAC.Variation.Perm
