import VariationPerm
namespace OPAC.Variation.Perm
open OPAC.Fibre
variable {X : Type} {A : World X} {h : Nat} {b : Int} {F : Bij X X}

theorem shortStride {d q : Int} (pb : 0<b) (w : 2*b<q)
    (cong : d%q=b%q) (small : (d.natAbs:Int)<q+b) : d=b ∨ d=b-q := by
  have eq (v : Int) (pos : 0≤v) (neg : v<q) (e : v%q=b%q) : v=b := by
    rwa [Int.emod_eq_of_lt pos neg,Int.emod_eq_of_lt (by omega) (by omega)] at e
  by_cases a : q≤d
  · have := eq (d-q) (by omega) (by omega) (by rw [Int.sub_emod_right,cong])
    omega
  by_cases c : 0≤d
  · exact .inl (eq d c (by omega) cong)
  by_cases g : 0≤d+q
  · have := eq (d+q) g (by omega) (by rw [Int.add_emod_right,cong])
    omega
  have := eq (d+q+q) (by omega) (by omega) (by rw [Int.add_emod_right,Int.add_emod_right,cong])
  omega

/-- A deficit forces an individual exceptional jump. This treats both
strides of the repair theorem, and in fact any positive integer stride. -/
theorem repairObstruction {C : Int → Int} (big : 1≤h) (pb : 0<b)
    (fin : finite C) (eq : A.n=expand h b C) (deficit : C 0<A.s)
    (step : ∀ x, (A.wt (F.f x)-A.wt x)%Fibre.width h b=b%Fibre.width h b)
    (per : ∀ x k, Fibre.run F.f x k=x ↔ k%period h=0)
    (flip : ∀ x, F.f (A.rev x)=A.rev (F.g x)) :
    ∃ x, Fibre.width h b+b ≤ ((A.wt (F.f x)-A.wt x).natAbs:Int) := by
  apply Classical.byContradiction
  intro e
  have w : 2*b<Fibre.width h b := Int.mul_lt_mul_of_pos_right (by omega) pb
  have s : Short A h b F := by
    intro x
    have r := shortStride pb w (step x) (by
      apply Int.lt_of_not_ge
      intro t
      exact e ⟨x,t⟩)
    omega
  exact (Int.not_le_of_gt deficit)
    (((actionCriterion A h b pb fin eq).mp ⟨F,s,per,flip⟩).2)

theorem repairLower {C : Int → Int} (big : 1≤h) (pb : 0<b)
    (fin : finite C) (eq : A.n=expand h b C) (deficit : C 0<A.s)
    (step : ∀ x, (A.wt (F.f x)-A.wt x)%Fibre.width h b=b%Fibre.width h b)
    (per : ∀ x k, Fibre.run F.f x k=x ↔ k%period h=0)
    (flip : ∀ x, F.f (A.rev x)=A.rev (F.g x)) :
    ∀ bound, Spread A F bound ∨ Jumps A F bound → b*(modulus h+1)≤bound := by
  obtain ⟨x,v⟩ := repairObstruction big pb fin eq deficit step per flip
  intro bound z
  have w : b*(modulus h+1)=Fibre.width h b+b := by
    rw [Int.mul_comm,Int.add_mul,Int.one_mul]
    simp [modulus,period,Fibre.width]
  rw [w]
  rcases z with u|u
  · have a : A.wt (F.f x)-A.wt x≤bound := u x 1
    have e : Fibre.run F.f (F.f x) (2*h)=x := by
      change Fibre.run F.f (Fibre.run F.f x 1) (2*h)=x
      rw [←Fibre.runAdd,Nat.add_comm]
      exact (per x _).mpr (Nat.mod_self _)
    have t := u (F.f x) (2*h)
    rw [e] at t
    omega
  · exact Int.le_trans v (u x)

#print axioms repairObstruction
#print axioms repairLower
end OPAC.Variation.Perm
