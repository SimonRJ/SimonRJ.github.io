import DissectCone
namespace OPAC.Dissect
noncomputable section
open Port (G geo geoSmall)
open Lattice (D)
set_option maxHeartbeats 0
set_option maxRecDepth 50000

-- Euler times the quintuple product series, before the Jacobi denominator
-- is cleared. Keep the two terms 1 and y*t^m separate.
def productTerm (p h N : Int) (b : Bool) (x : Pair) :=
  atN N (p*p*(pent x.1+quint x.2 b)+2*p*h*power x.2 b) (sigma (x.1+x.2))

def product (p h N : Int) :=
  evalZ (productTerm p h N false) + evalZ (productTerm p h N true)

def axial (p r : Int) (g : G) := (!g.1) &&
  (if p=7 then axis7 r g.2.1 g.2.2 else axis5 r g.2.1 g.2.2)

def axialPart (p r : Int) (b : Bool) (g : G) :=
  let h := if p=7 then 1 else -1
  let t := if p=7 then 2*r else -r
  (!g.1) && decide ((g.2.1-h)%p=0 ∧ (g.2.2-h-(if b then t else -t))%p=0)

theorem axialSplit (p g r N : Int) (h : allowed p g r) :
    mass N (axial p r) = mass N (axialPart p r false) + mass N (axialPart p r true) := by
  unfold mass
  have add (l : List G) (f t : G → Int) :
      total l f + total l t = total l (fun x => f x + t x) := by
    simpa using (linear 1 1 f t l).symm
  rw [add];apply totalBy
  rintro ⟨w,a,b⟩ _
  rcases h with ⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩ <;> cases w <;>
    simp [axial,axialPart,axis5,axis7] <;> (repeat' split) <;> omega

def axialU7 (r : Int) (b : Bool) (x : Pair) : G :=
  (false,1+7*x.1,if b then 1+2*r+7*x.2 else 1-2*r-7*x.2)
def axialU5 (r : Int) (b : Bool) (x : Pair) : G :=
  (false,-1-5*x.1,if b then -1-r-5*x.2 else -1+r+5*x.2)

theorem transform7 (r N : Int) (b : Bool) :
   mass N (axialPart 7 r b) = evalZ (productTerm 7 (2*r) (N-(8+12*r*r-14*r)) b) := by
  let v (g : G) : Pair := ((g.2.1-1)/7, if b then (g.2.2-1-2*r)/7 else (1-2*r-g.2.2)/7)
  rw [transfer N _ (axialU7 r b) v]
  · apply extEval
    rintro ⟨a,m⟩
    have e (i j : Int) : D i j=pent i+pent j := by unfold D pent;grind
    have ep := axisD7 m (2*r)
    have ep' := (axisD7 a 0).1
    have s := axisSign a m r
    cases b <;>
      simp only [geoMass,axialU7,Bool.false_eq_true,↓reduceIte,e,atN,productTerm,
        s.1,s.2.1,←ep',ep.2.1,ep.2.2] <;> unfold pent <;> grind
  · rintro ⟨a,m⟩;cases b <;> simp [v,axialU7] <;> omega
  · rintro ⟨f,a,m⟩ _ h
    cases f <;> cases b <;> simp [axialPart,axialU7,v] at h ⊢ <;> omega
  · rintro ⟨a,m⟩ _;cases b <;> simp [axialPart,axialU7] <;> omega

theorem axisIdentity7 (r N : Int) (h : 0<r ∧ 2*r<7) :
   mass N (axial 7 r) = product 7 (2*r) (N-(8+12*r*r-14*r)) := by
  rw [axialSplit 7 4 _ _ (.inr ⟨rfl,rfl,by omega⟩),transform7,transform7];rfl

theorem transform5 (r N : Int) (b : Bool) :
   mass N (axialPart 5 r b) =
    sigma r * evalZ (productTerm 5 r (N-(4+3*r*r-5*r)) b) := by
  let u := axialU5 r b
  let v (g : G) : Pair := ((-1-g.2.1)/5, if b then (-1-r-g.2.2)/5 else (g.2.2+1-r)/5)
  have left : ∀ x, v (u x)=x := by
    rintro ⟨a,m⟩;cases b <;> simp [v,u,axialU5] <;> omega
  have fin : finite (fun x => geoMass N (u x)) :=
    inList (enum (geoSmall N)) _ _ v left (fun x hx => (enumMem _ _).mpr (active _ _ hx))
  rw [transfer N _ u v left]
  · have w : (fun x => geoMass N (u x)) =
        (fun x => sigma r * productTerm 5 r (N-(4+3*r*r-5*r)) b x) := by
      funext x
      rcases x with ⟨a,m⟩
      have e (i j : Int) : D i j=pent i+pent j := by unfold D pent;grind
      have ep := axisD5 m r
      have ep' := (axisD5 (-a) 0).1
      have s := axisSign (-a) m r
      have z : sigma (-a+m+r) = sigma r * sigma (a+m) := by
        unfold sigma;(repeat' split) <;> omega
      rw [Int.neg_neg] at ep'
      have eq : -1-5*a= -1+5*(-a) := by omega
      cases b <;> simp only [u,geoMass,axialU5,Bool.false_eq_true,↓reduceIte,e,atN,productTerm,
        eq,s.2.2.1,s.2.2.2,z,←ep',ep.2.1,ep.2.2] <;> unfold pent <;> grind
    rw [w] at fin ⊢
    let term := productTerm 5 r (N-(4+3*r*r-5*r)) b
    have f : finite term := by
      refine Small.sub fin ?_
      intro x hx
      change sigma r * term x ≠ 0
      unfold sigma;split <;> omega
    simpa using evalLinear (sigma r) 0 term term f f
  · rintro ⟨f,a,m⟩ _ h
    cases f <;> cases b <;> simp [axialPart,axialU5,v,u] at h ⊢ <;> omega
  · rintro ⟨a,m⟩ _;cases b <;> simp [axialPart,axialU5,u] <;> omega

theorem axisIdentity5 (r N : Int) (h : 0<r ∧ 2*r<5) :
   mass N (axial 5 r) = sigma r * product 5 r (N-(4+3*r*r-5*r)) := by
  rw [axialSplit 5 3 _ _ (.inl ⟨rfl,rfl,by omega⟩),transform5,transform5,product,Int.mul_add]
