import Dissect

/-!
The intermediate tables for the two dissections. The main proof in
Dissect computes the final weights directly from the tags. This file
checks the intermediate formulas too. All weights are Laurent vectors
modulo z^p-1, prior to evaluating at a primitive root.
-/
namespace OPAC.Dissect.Table
open Lattice (Q D)
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

def form (f : Bool) (u v : Int) :=
  if f then 3*(u*u+v*v) else u*u+4*u*v+v*v

theorem shifted7 (f : Bool) (u v : Int) :
    height f (u+1) (v+1) - 8 = form f u v + 7*(u+v) := by
  cases f <;> simp [height,Q,D,form] <;> grind

theorem shifted5 (f : Bool) (u v : Int) :
    height f (u-1) (v-1) - 4 = form f u v - 5*(u+v) := by
  cases f <;> simp [height,Q,D,form] <;> grind

def dc (p a b i : Int) := d p (a+b) i + d p (a-b) i

theorem dcMul (p a b i : Int) :
    dc p a b i = d p a (i-b) + d p a (i+b) := by
  unfold dc d e
  grind

def W (p r : Int) (f : Bool) (u v i : Int) :=
  if f then dc p (3*r) (3*(u+v)) i + dc p (3*r) (3*(u-v)) i
  else dc p r (u-v) i + dc p (2*r) (u+2*v) i + dc p (2*r) (2*u+v) i +
    if p=7 then dc p (3*r) (3*(u+v)) i else 0

-- Averaging with the transpose and multiplying the weight by d_3 or d_2.
theorem numerator7 : ∀ r : Fin 3, ∀ f : Bool, ∀ u v i : Fin 7,
    numerator 7 4 (r.val+1) f (u.val+1) (v.val+1) i.val =
      -2*(W 7 (r.val+1) f u.val v.val (i.val-3:Int) -
        W 7 (r.val+1) f u.val v.val (i.val+3:Int)) := by decide +kernel

theorem numerator5 : ∀ r : Fin 2, ∀ u v i : Fin 5,
    numerator 5 3 (r.val+1) false (u.val-1:Int) (v.val-1:Int) i.val =
      -2*(W 5 (r.val+1) false u.val v.val (i.val-2:Int) -
        W 5 (r.val+1) false u.val v.val (i.val+2:Int)) := by decide +kernel

def same (p u v a b : Int) : Bool := decide ((u-a)%p=0 ∧ (v-b)%p=0)

def orbit (p u v a b : Int) : Bool :=
  same p u v a b || same p u v b a || same p u v (-a) (-b) || same p u v (-b) (-a)

def full (p u v a b : Int) : Bool :=
  orbit p u v a b || orbit p u v a (-b)

def size7 (f : Bool) (a b : Int) :=
  ((List.range 7).flatMap fun (u : Nat) => (List.range 7).filter fun (v : Nat) =>
    if f then full 7 u v a b else orbit 7 u v a b).length

theorem sizeTable7 : size7 false 1 (-1)=2 ∧ size7 false 1 (-3)=4 ∧
    size7 false 3 3=2 ∧ size7 true 0 2=4 ∧ size7 true 3 3=4 := by decide +kernel

theorem pure7 : ∀ f : Bool, ∀ u v : Fin 7, form f u.val v.val %7=0 ↔
    u.val=0 ∧ v.val=0 := by decide +kernel

theorem zero7 : ∀ f : Bool, ∀ u v : Fin 7,
    (form f u.val v.val %7=1 ↔
      (if f then orbit 7 u.val v.val 1 2 || orbit 7 u.val v.val 1 (-2)
       else orbit 7 u.val v.val 1 0 || orbit 7 u.val v.val 1 3)=true) ∧
    (form f u.val v.val %7=1 → ∀ i : Fin 7,
      W 7 1 f u.val v.val i.val=(if f then -1 else 1)*d 7 2 i.val) := by decide +kernel

theorem cone7 : ∀ u v : Fin 7,
    (form false u.val v.val %7=5 ↔
      (orbit 7 u.val v.val 1 (-1) || orbit 7 u.val v.val 1 (-3) ||
        orbit 7 u.val v.val 3 3)=true) ∧
    (form false u.val v.val %7=5 → ∀ r : Fin 3, ∀ i : Fin 7,
      W 7 (r.val+1) false ((r.val+1:Int)*u.val) ((r.val+1:Int)*v.val) i.val=
      d 7 (r.val+1) i.val + (if orbit 7 u.val v.val 1 (-1) then 5 else -2) *
        d 7 (3*(r.val+1)) i.val) := by decide +kernel

theorem definite7 : ∀ u v : Fin 7,
    (form true u.val v.val %7=5 ↔
      (full 7 u.val v.val 0 2 || full 7 u.val v.val 3 3)=true) ∧
    (form true u.val v.val %7=5 → ∀ r : Fin 3, ∀ i : Fin 7,
      W 7 (r.val+1) true ((r.val+1:Int)*u.val) ((r.val+1:Int)*v.val) i.val=
      if full 7 u.val v.val 0 2 then 2*d 7 (2*(r.val+1)) i.val-2*d 7 (3*(r.val+1)) i.val
      else 2*d 7 (3*(r.val+1)) i.val-d 7 (r.val+1) i.val) := by decide +kernel

theorem pure5 : ∀ u v : Fin 5, (form false u.val v.val %5=0 ↔
    u.val=0 ∧ v.val=0) ∧
    (form false u.val v.val %5=0 → ∀ r : Fin 2, ∀ i : Fin 5,
      W 5 (r.val+1) false u.val v.val i.val=2*(d 5 (r.val+1) i.val+2*d 5 (2*(r.val+1)) i.val))
    := by decide +kernel

theorem zero5 : ∀ u v : Fin 5,
    (form false u.val v.val %5=1 ↔
      (orbit 5 u.val v.val 0 1 || orbit 5 u.val v.val 1 1)=true) ∧
    (form false u.val v.val %5=1 → ∀ i : Fin 5, W 5 1 false u.val v.val i.val=0)
    := by decide +kernel

theorem cone5 : ∀ u v : Fin 5,
    (form false u.val v.val %5=3 ↔
      (orbit 5 u.val v.val 1 2 || orbit 5 u.val v.val 1 (-1))=true) ∧
    (form false u.val v.val %5=3 → ∀ r : Fin 2, ∀ i : Fin 5,
      W 5 (r.val+1) false ((r.val+1:Int)*u.val) ((r.val+1:Int)*v.val) i.val=
      d 5 (r.val+1) i.val + (if orbit 5 u.val v.val 1 2 then 2 else -3) *
        d 5 (2*(r.val+1)) i.val) := by decide +kernel

theorem definite5 : ∀ u v : Fin 5,
    form true u.val v.val %5=3 ↔ orbit 5 u.val v.val 0 1=true := by decide +kernel

-- Simplification of the two remaining coefficients in the seven-dissection.
-- Subtraction at index zero removes multiples of 1+z+...+z^(p-1).
theorem final7 : ∀ r : Fin 3, ∀ i : Fin 7,
    -diff (dd 7 3 (3*(r.val+1))) i.val =
      diff (Dissect.cone7 (r.val+1)) i.val ∧
    -diff (dd 7 3 (r.val+1)) i.val + 4*diff (dd 7 3 (3*(r.val+1))) i.val -
      2*diff (dd 7 3 (2*(r.val+1))) i.val =
      7*diff (axial7 (r.val+1)) i.val := by decide +kernel

theorem final5 : ∀ i : Fin 5,
    dd 5 2 2 i.val=c 5 1 i.val-2*e 5 0 i.val ∧
    dd 5 1 2 i.val=c 5 2 i.val-c 5 1 i.val := by decide +kernel

#print axioms numerator7
#print axioms numerator5
#print axioms sizeTable7
#print axioms cone7
#print axioms definite7
#print axioms cone5
#print axioms final7
#print axioms final5
end OPAC.Dissect.Table
