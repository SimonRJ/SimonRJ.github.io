import DissectWinSum
/-!
The two pentagonal factors are exactly the two Euler operators.
The remaining pairs cancel at 11d+6 by reflection x ↦ 3-x.
-/
namespace OPAC.Crank.Op.Win
noncomputable section
open Dissect (sigma total)
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

theorem signEq (x y : Int) (h : good x y) :
    3*size (push 0 0 x y)=3*x+y-L x y 0+R x y 0 := by
  obtain ⟨p,r,u,v⟩ := pushSpec 0 0 x y h
  rw [sizeEq,p,r,u,v]

theorem mirror (x y : Int) (h : good x y) :
    good (3-x) y ∧ q (3-x) y=q x y ∧ s (3-x) y= -s x y := by
  have g : good (3-x) y := by unfold good at *;omega
  have e := qEq _ _ h;have d := qEq _ _ g
  have a := signEq _ _ h;have b := signEq _ _ g
  refine ⟨g,by grind,?_⟩
  have t : L (3-x) y 0= -R x y 0 := by unfold L R;(repeat' split) <;> omega
  have u : R (3-x) y 0= -L x y 0 := by unfold L R;(repeat' split) <;> omega
  rw [t,u] at b
  unfold s sigma;split <;> split <;> omega

theorem anisotropic (x y : Int) (h : (x*x+y*y)%11=0) : x%11=0 := by
  have f : ∀ u v : Fin 11, ((u.val:Int)*u.val+(v.val:Int)*v.val)%11=0 → (u.val:Int)=0 := by
    decide +kernel
  have e := f (Dissect.res 11 x (by decide)) (Dissect.res 11 y (by decide))
  simp only [Dissect.res_val] at e
  apply e
  change (x%11*(x%11)+y%11*(y%11))%11=0
  rw [Int.add_emod,←Int.mul_emod,←Int.mul_emod,←Int.add_emod]
  exact h

theorem residue (x y : Int) (h : good x y) (r : q x y%11=6) : (2*x-3)%11=0 := by
  have a := qEq _ _ h
  apply anisotropic _ (2*y-1)
  rw [show (2*x-3)*(2*x-3)+(2*y-1)*(2*y-1)=24*q x y+10 by grind]
  omega

theorem vanish (k : Nat) (n : Int) (le : n≤k) (r : n%11=6) (i : Int) :
    reduced k n i=0 := by
  apply signedCancel _ (Pick.noRepeat _) _ (fun z => (3-z.1,z.2))
  rintro ⟨x,y⟩ _ nz
  obtain ⟨h,c⟩ := termSpec _ _ _ nz
  change good x y at h
  change q x y=n at c
  obtain ⟨g,u,v⟩ := mirror x y h
  have z := residue x y h (by omega)
  have eq : root 11 (n-q x y) (i-5*(3-x)-2*y)=root 11 (n-q x y) (i-5*x-2*y) :=
    congrRow (rootPer 11 _) _ _ (by omega)
  refine ⟨chargesMem g (by change q (3-x) y≤k;omega),?_,?_⟩
  · simp;omega
  · simp only [term,ite_eq_left h,ite_eq_left g,u,v,eq,Int.neg_mul]

def four (k : Nat) (f : S) := J 5 k (J 2 k (J (-4) k (J 3 k f)))
theorem expandFour (k : Nat) (n i : Int) (le : n≤k) :
    four k (root 11) n i=total (cube k) (left n i) := by
  have a := rootLow 11
  have b := Jlow 3 k a
  have c := Jlow (-4) k b
  have d := Jlow 2 k c
  rw [four,jac _ _ _ _ _ d le,cube,rectTotal]
  apply totalEq;intro u
  have u0 := (bnd u).1
  rw [jac _ _ _ _ _ c (by omega),mulTotal,rectTotal]
  apply totalEq;intro v
  have v0 := (bnd v).1
  rw [jac _ _ _ _ _ b (by omega),mulTotal,mulTotal,rectTotal]
  apply totalEq;intro w
  have w0 := (bnd w).1
  rw [jac _ _ _ _ _ a (by omega),mulTotal,mulTotal,mulTotal]
  apply totalEq;intro z
  have e : n-tri u-tri v-tri w-tri z=n-cost (u,v,w,z) := by simp only [cost];omega
  have f : root 11 (n-cost (u,v,w,z)) (i-5*u-2*v- -4*w-3*z)=
      root 11 (n-cost (u,v,w,z)) (i-5*X (u,v,w,z)-2*Y (u,v,w,z)) :=
    congrRow (rootPer 11 _) _ _ (by simp only [X,Y];omega)
  simp only [left,size,e,f,sigmaAdd,Int.mul_assoc]

theorem expandTwo (k : Nat) (n i : Int) (le : n≤k) :
    E 0 k (E 0 k (reduced k)) n i=total (shape k) (right n i) := by
  have a := reducedLow k
  rw [eul _ _ _ _ (lowE _ _ a) le,shape,rectTotal]
  apply totalEq;intro x
  have x0 := (pentNN x).1
  rw [eul _ _ _ _ a (by omega),mulTotal,rectTotal]
  apply totalEq;intro y
  rw [reduced,mulTotal,mulTotal];rfl

theorem winquist (k : Nat) : agree k (four k (root 11)) (E 0 k (E 0 k (reduced k))) := by
  intro n le i
  rw [expandFour k n i le,remove k n i le,transform k n i le,expandTwo k n i le]

#print axioms vanish
#print axioms winquist
