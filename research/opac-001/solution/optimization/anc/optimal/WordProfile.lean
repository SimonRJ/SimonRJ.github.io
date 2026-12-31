import Closure
open OPAC.Fibre OPAC.Variation.Perm
namespace OPAC.Words

theorem profile {X : Type} {A : World X} {B : Int → Int} {h m N : Nat}
    (big : 1≤h) (x : X) (fin : limit B N) (hist : A.n=expand h 1 B)
    (pos : ∀ i, 0 ≤ B i) (near : B 1=m) (fixed : A.s=B 0+2*m) :
    Bounds A h m ∧ Optimal A h m := by
  have sy := centerSymm A h 1 (by decide) ⟨N,fin⟩ hist
  have a := pos 0
  have b := sy 1
  have val (i : Int) : defect B A.s i = if i=0 then (m:Int) else 0 := by
    have := pos i
    unfold defect
    split <;> omega
  have test : Test B A.s := by
    constructor
    · intro i
      have := pos i
      simp only [rest,val]
      by_cases u : i=1
      · subst i;simp;omega
      by_cases v : i= -1
      · subst i;simp;omega
      rw [ite_eq_right (by omega : i-1≠0),ite_eq_right (by omega : i+1≠0)]
      split <;> omega
    · simp [rest,val];omega
  have e : Dsum B A.s N=m := by
    unfold Dsum
    rw [onePoint (ndSpan N) (spanMem.mpr (by omega : -(N:Int)≤0 ∧ 0≤(N:Int))) _
      (by intro i _ z;rw [val,ite_eq_right z]),val,ite_eq_left rfl]
  have t := universal big x fin hist
  rw [e] at t
  exact ⟨t.1,t.2.2 test⟩
#print axioms profile
end OPAC.Words

namespace OPAC.Words
def ways (t : Int) : Int := if t<0 then 0 else (t/3-t%2)/2+1
def coeff (h : Nat) (i : Int) := ways (2*(h:Int)-3-i.natAbs)
theorem triples {X : Type} {A : World X} {h m : Nat} (x : X)
    (hm : 1≤m) (casesH : h=3*m ∨ h+1=3*m)
    (hist : A.n=expand h 1 (coeff h)) (fixed : A.s=h) :
    Bounds A h m ∧ Optimal A h m := by
  apply profile (N:=2*h) (by omega) x _ hist
  · intro i;unfold coeff ways;split <;> omega
  · unfold coeff ways;split <;> omega
  · unfold coeff ways;split <;> omega
  · intro i v;unfold coeff ways;split <;> omega
#print axioms triples
end OPAC.Words
