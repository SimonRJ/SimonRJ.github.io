import LawsExec
namespace OPAC.Engine
open OPAC.Fibre OPAC.Variation.Perm
noncomputable section
open Classical

theorem scaling {X : Type} (l : List X) (f : X → Int) (a : Int) :
    Fibre.total l (fun x => a*f x)=a*Fibre.total l f := by
  induction l with
  | nil => simp
  | cons x l ih => rw [step,step,ih,Int.mul_add]

theorem smallSteps (p j : Int) (hp : 5≤p) (g : j%p=1%p) (u : j.natAbs≤(p+1:Int)) :
    j=1-p ∨ j=1 ∨ j=p+1 := by
  have v := Int.emod_add_mul_ediv j p
  rw [g,Int.emod_eq_of_lt (by decide) (by omega)] at v
  have b : -1≤j/p ∧ j/p≤1 := by
    constructor
    · apply Classical.byContradiction;intro a
      have e := Int.mul_le_mul_of_nonneg_left (show j/p≤ -2 by omega) (show 0≤p by omega)
      rw [Int.mul_neg,show p*2=p+p by omega] at e;omega
    · apply Classical.byContradiction;intro a
      have e := Int.mul_le_mul_of_nonneg_left (show 2≤j/p by omega) (show 0≤p by omega)
      rw [show p*2=p+p by omega] at e;omega
  rcases (show j/p= -1 ∨ j/p=0 ∨ j/p=1 by omega) with e|e|e <;> rw [e] at v <;> simp at v <;> omega

def diff {X : Type} (A : World X) (F : Bij X X) (x : X) := A.wt (F.f x)-A.wt x

theorem price {X : Type} (A : World X) (F : Bij X X) (h : Nat) (big : 2≤h)
    (l : Variation.Perm.Laws A h F) (g : Jumps A F (modulus h+1)) :
    Cost A F=2*(modulus h-1)*((A.all.length:Int)/modulus h+num A.toEnum (fun x => diff A F x=modulus h+1)) := by
  let p := modulus h
  let j := diff A F
  let up := fun x => ind (j x=p+1)
  let down := fun x => ind (j x<0)
  have hp : 5≤p := by unfold p modulus Variation.Perm.period;omega
  have d (x : X) := smallSteps p (j x) hp (l.step x) (g x)
  have z : Fibre.total A.all j=0 := by
    unfold j diff;rw [totalSub,←changeVar A.toEnum A.toEnum F A.wt,Int.sub_self]
  have t : Fibre.total A.all j=Fibre.total A.all (fun x => 1+p*(up x-down x)) := by
    apply byTerms;intro x _
    unfold up down
    rcases d x with u|u|u <;> rw [u] <;> simp [ind,show ¬1-p=p+1 by omega,
      show 1-p<0 by omega,show ¬(1:Int)=p+1 by omega,show ¬p+1<0 by omega] <;> omega
  rw [z,totalAdd,totalConst,Int.mul_one,scaling,totalSub] at t
  have w : (A.all.length:Int)=p*(Fibre.total A.all down-Fibre.total A.all up) := by
    rw [←Int.neg_sub (Fibre.total A.all up),Int.mul_neg];omega
  have k : Cost A F=Fibre.total A.all (fun x => j x+2*(p-1)*down x) := by
    apply byTerms
    intro x _
    change ((j x).natAbs:Int)=_
    unfold down
    rcases d x with u|u|u <;> rw [u] <;> simp [ind,show 1-p<0 by omega,show ¬p+1<0 by omega] <;> omega
  change Cost A F=2*(p-1)*((A.all.length:Int)/p+Fibre.total A.all up)
  rw [k,totalAdd,z,Int.zero_add,scaling,w,Int.mul_ediv_cancel_left _ (by omega),Int.sub_add_cancel]
#print axioms price
end
end OPAC.Engine
