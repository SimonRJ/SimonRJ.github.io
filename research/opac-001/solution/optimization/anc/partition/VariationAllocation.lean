import VariationMixed
import VariationLower

/-! Allocate the mixed slots to individual objects and attain the bounds
on the same reversible permutation, under explicit coefficient hypotheses. -/
namespace OPAC.Variation.Perm
open OPAC.Fibre OPAC.Port
noncomputable section
open Classical
variable {X Y Z : Type} {A : World X} {B : World Y} {D : World Z}
  {F : Bij X X} {h : Nat} {n k : Nat}

theorem allocateLaws (big : 2≤h) (d : A.Iso (deck big B D)) :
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

theorem allocateSpread (big : 2≤h) (d : A.Iso (deck big B D)) :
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

theorem allocateCost (big : 2≤h) (d : A.Iso (deck big B D)) :
    Cost A (turn d.toBij)=2*(modulus h-1)*((A.all.length:Int)/modulus h+D.all.length) := by
  have v : (A.all.length:Int)/modulus h=(B.all.length:Int)+D.all.length := by
    rw [Crank.equalSize A.toEnum (deck big B D).toEnum d.toBij]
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

theorem defectLe {p : Int} (hp : 5≤p) (o : Cycle p) : exceptional o≤excess o := by
  unfold exceptional
  split
  · exact (estimates hp o).1
  · rename_i g
    apply wide_excess hp o (a:=0)
    simp only [Int.mul_zero,Int.add_zero]
    apply Classical.byContradiction
    intro v
    apply g
    intro x m y t
    have z : ¬p+1≤y-x := fun q => v ⟨x,m,y,t,q⟩
    have d : y-x≠p := by
      intro b
      have a : y%p=x%p := by rw [show y=x+p by omega,Int.add_emod_right]
      have := sameResidue hp t m a
      omega
    omega

theorem charge (big : 2≤h) (l : Laws A h F) :
    2*(modulus h-1)*((A.all.length:Int)/modulus h+Exceptions l) ≤ Cost A F := by
  have hp : 5≤modulus h := by unfold modulus period;omega
  have g : Exceptions l ≤ count (extracted l) excess :=
    totalLE (extracted l) (f:=exceptional) (g:=excess) (defectLe hp)
  have u := totalLower hp (extracted l)
  have z := orbitCount hp (weightList l)
  rw [Scores,List.length_map] at z
  rw [costWords l] at u
  rw [z]
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left (Int.add_le_add_left g _) (by omega)) u

/-- Midpoint quotient of a mixed allocation. -/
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

def Attains (l : Laws A h F) (e : Int) :=
  Spread A F (modulus h+1) ∧ Jumps A F (modulus h+1) ∧ Exceptions l=e ∧
  Cost A F=2*(modulus h-1)*((A.all.length:Int)/modulus h+e)

theorem realiseOptimal (big : 2≤h) {e : Int} (c : Coefficients A h e)
    (lo : ∀ {F}, (l : Laws A h F) → Lower l e) :
    ∃ (F : Bij X X) (l : Laws A h F), Attains l e := by
  obtain ⟨C,T,N,M,s,t,b,r,a,g,w⟩ := c
  obtain ⟨u,v,_⟩ := familyData b
  obtain ⟨j,k,z⟩ := familyData r
  have eq : A.n=(deck big (family b) (family r)).n := by
    funext m
    rw [a,expanded,deckHist,u,j]
  have fixed : A.s=(deck big (family b) (family r)).s := by
    rw [g,deckFixed,v,k]
  let d := World.classify A (deck big (family b) (family r)) eq fixed
  let l := allocateLaws big d
  obtain ⟨q,y⟩ := allocateSpread big d
  have p := allocateCost big d
  rw [z,w] at p
  refine ⟨turn d.toBij,l,q,y,?_,p⟩
  have low := (lo l).2.2.2 q
  have high := charge big l
  rw [p] at high
  have v := Int.le_of_mul_le_mul_left high (by unfold modulus period;omega)
  omega

theorem rankAttain (prog : (h=2 ∧ n=5*k+4) ∨ (h=3 ∧ n=7*k+5))
    (c : Coefficients (Crank.rankWorld n) h (rankE (modulus h) n)) :
    ∃ (F : Bij (Part n) (Part n)) (l : Laws (Crank.rankWorld n) h F),
      Attains l (rankE (modulus h) n) :=
  realiseOptimal (by omega) c (rankLower prog)

theorem crankAttain (v : 2≤n) (pos : 1≤k)
    (prog : (h=2 ∧ n=5*k+4) ∨ (h=3 ∧ n=7*k+5) ∨ (h=5 ∧ n=11*k+6))
    (c : Coefficients (Crank.ordinary v) h (crankE k)) :
    ∃ (F : Bij (Part n) (Part n)) (l : Laws (Crank.ordinary v) h F),
      Attains l (crankE k) :=
  realiseOptimal (by omega) c (crankLower v pos prog)

#print axioms allocateLaws
#print axioms allocateCost
#print axioms charge
#print axioms realiseOptimal
#print axioms rankAttain
#print axioms crankAttain
end
end OPAC.Variation.Perm
