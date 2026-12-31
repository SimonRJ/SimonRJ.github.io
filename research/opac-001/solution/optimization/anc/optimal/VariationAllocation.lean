import VariationMixed


/-! Allocate the mixed slots to individual objects and attain the bounds
on the same reversible permutation, under explicit coefficient hypotheses. -/
namespace OPAC.Variation.Perm
open OPAC.Fibre
noncomputable section
open Classical
theorem equalSize {X Y : Type} (a : Enum X) (b : Enum Y) (u : Bij X Y) :
    a.all.length=b.all.length := by
  have t := (same (image a u) b).length_eq
  simpa [image] using t

variable {X Y Z : Type} {A : World X} {B : World Y} {D : World Z}
  {F : Bij X X} {h : Nat} {n k : Nat}

theorem allocateLaws (big : 1≤h) (d : A.Iso (deck big B D)) :
    Laws A h (turn d.toBij) := by
  refine ⟨?_,fun x => (exactPeriod _ _ _).mpr (Nat.mod_self _),?_⟩
  · intro x
    rw [←d.weight,←d.weight x]
    change ((deck big B D).wt (d.toBij.f ((turn d.toBij).f x))-
      (deck big B D).wt (d.toBij.f x))%modulus h=_
    rw [turnF]
    simp only [deck]
    rw [show ∀ a b c : Int, a+b-(a+c)=b-c by intros;omega]
    exact offsetMove big _ _
  · intro x
    apply inject d.toBij
    rw [turnF,d.comm,d.comm,turnG]
    exact Prod.ext rfl (nextRev _)

theorem allocateSpread (big : 1≤h) (d : A.Iso (deck big B D)) :
    Spread A (turn d.toBij) (modulus h+1) ∧ Jumps A (turn d.toBij) (modulus h+1) := by
  have w (x y : X) (e : (d.f y).1=(d.f x).1) :
      A.wt y-A.wt x≤modulus h+1 := by
    rw [←d.weight y,←d.weight x]
    simp only [deck,e]
    have := offsetRange (isBent (d.f x).1) (d.f x).2
    have := offsetRange (isBent (d.f x).1) (d.f y).2
    unfold modulus period
    omega
  constructor
  · exact fun x i => w _ _ (turnIndex d.toBij x i).1
  · intro x
    have e := (turnIndex d.toBij x 1).1
    have a : A.wt ((turn d.toBij).f x)-A.wt x≤modulus h+1 := w _ _ e
    have b : A.wt x-A.wt ((turn d.toBij).f x)≤modulus h+1 := w _ _ e.symm
    omega

theorem allocateCost (big : 1≤h) (d : A.Iso (deck big B D)) :
    Cost A (turn d.toBij)=2*(modulus h-1)*((A.all.length:Int)/modulus h+D.all.length) := by
  have v : (A.all.length:Int)/modulus h=(B.all.length:Int)+D.all.length := by
    rw [equalSize A.toEnum (deck big B D).toEnum d.toBij]
    change ((slots (mixed B D) h 1).all.length:Int)/modulus h=_
    rw [slotsLength,Int.natCast_mul,Int.mul_ediv_cancel _ (Int.ne_of_gt (room h))]
    simp [mixed]
  rw [v,←rowPrice big B D]
  unfold Cost
  rw [changeVar A.toEnum (deck big B D).toEnum d.toBij]
  apply byTerms
  intro x _
  rw [←d.weight,←d.weight x]
  exact congrArg (fun y => (((deck big B D).wt y-(deck big B D).wt (d.f x)).natAbs:Int))
    (turnF d.toBij x)

def combine (C T : Int → Int) (j : Int) := C j+(T (j+1)-T j+T (j-1))

theorem expanded (h : Nat) (C T : Int → Int) (m : Int) :
    expand h 1 (combine C T) m = expand h 1 C m+
      (expand h 1 T (m+1)-expand h 1 T m+expand h 1 T (m-1)) := by
  unfold expand combine
  rw [totalAdd,totalAdd,totalSub]
  have a (i : Nat) : m-shift h 1 i+1=m+1-shift h 1 i := by omega
  have b (i : Nat) : m-shift h 1 i-1=m-1-shift h 1 i := by omega
  simp only [a,b]

def Coefficients (A : World X) (h : Nat) (e : Int) :=
  ∃ (C T : Int → Int) (N M s t : Nat), Census C N s ∧ Census T M t ∧
    A.n=expand h 1 (combine C T) ∧ A.s=(s:Int)+t ∧ Fibre.total (span M) T=e


end
end OPAC.Variation.Perm
