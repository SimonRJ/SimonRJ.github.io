import Marks
/-! Intermediate residue tables of the labelled extraction.
    These checks use the original lists of decorations, including their order. -/
namespace OPAC.Port.Audit
open Lattice (Q D T)
open Tiles (degree)
set_option maxHeartbeats 40000000
set_option maxRecDepth 25000

def sign (x : Int) : Int := if x%2=0 then 1 else -1

def vector (s : Bool) (f : Int → Int) :=
  (List.range (p s).toNat).map (fun v : Nat => f v)

-- Take just e=0 to remove the factor 1-z from the original list.
def lattice (s q : Bool) (a b v : Int) :=
  ((hs s q).map fun z =>
    if !z.2.1 && testH s a b v (some z) then sign (minus s z.1) else 0).sum

def rows (s q : Bool) :=
  let l := (List.range (p s).toNat).map Int.ofNat
  (l.flatMap fun a => l.map (Prod.mk a)).filter (fun x =>
    decide (x.1 ≤ x.2 ∧ (if q then Q else D) x.1 x.2 % p s = (if s then 2 else 0)))

theorem pairs :
    rows false true=[(0,0),(0,4),(3,3),(3,4)] ∧
    rows true true=[(0,1),(0,5),(1,2),(2,4)] ∧
    rows true false=[(0,3),(0,6),(2,3),(2,6)] := by decide +kernel

def orderSum (s q : Bool) (x : Int × Int) (v : Int) :=
  lattice s q x.1 x.2 v + lattice s q x.2 x.1 v

def difference (s : Bool) (f : Int → Int) (v : Int) := f v - f ((v-1)%p s)

theorem residueFive :
    (rows false true).all (fun x =>
      decide (vector false (orderSum false true x)=[0,0,0,0,0] ∧
        (x.1=x.2 → vector false (lattice false true x.1 x.2)=[0,0,0,0,0])))=true := by
  decide +kernel

theorem residueSeven :
    (rows true true).all (fun x =>
       decide (vector true (orderSum true true x)=[4,4,4,2,2,2,2] ∧
               vector true (difference true (orderSum true true x))=[2,0,0,-2,0,0,0]))=true ∧
    (rows true false).all (fun x =>
       decide (vector true (orderSum true false x)=[0,0,0,2,2,2,2] ∧
               vector true (difference true (orderSum true false x))=[-2,0,0,2,0,0,0]))=true := by
  decide +kernel

-- U is obtained by taking the first external copy of each lane. The third
-- family contributes one internal copy here, and both in the product.
def U (s : Bool) (u v : Int) : Int :=
  ((lanes s).map fun l =>
    if l.2.2 then 0 else
    sign (minus s l) *
      ((if (l.1*u+l.2.1)%p s=v then 1 else 0) -
       (if (l.1*(1-u)+l.2.1)%p s=v then 1 else 0))).sum

def product (s : Bool) (u v : Int) : Int :=
  ((es s).map fun z => if testE s u v z then sign (shade s z.1) else 0).sum

def predicted (s : Bool) (u v : Int) :=
  let delta := if special s u then sign (offset s u) else 0
  let term := (if v=inc s-1 then 1 else 0) - (if v=inc s then 1 else 0)
  delta * deg s * term

def checkEndpoints (s : Bool) :=
  (List.range (p s).toNat).all (fun i => (List.range (p s).toNat).all (fun j =>
    let u : Int := i
    let v : Int := j
    decide (U s ((1-u)%p s) v = -U s u v ∧
      product s u v = predicted s u v ∧
      product s u v = (if s then 2 else 1) *
        ((List.finRange 4).map (fun a =>
          sign (neg s a) * U s u ((v-power s a)%p s))).sum)))

theorem endcalc : checkEndpoints false=true ∧ checkEndpoints true=true := by decide +kernel
theorem middle :
    vector false (U false 2)=[-1,0,1,2,-2] ∧
    vector true (U true 3)=[-2,-3,3,2,1,0,-1] ∧
    vector false (difference false (U false 2))=[1,1,1,1,-4] ∧
    vector true (difference true (U true 3))=[-1,-1,6,-1,-1,-1,-1] ∧
    vector false (product false 2)=[5,-5,0,0,0] ∧
    vector true (product true 3)=[0,0,14,-14,0,0,0] := by decide +kernel

def actionsAtFour :=
  (mix false).filter (takeE false ((-1:Int)%5) (residue false 1 (-1,[2,2])))
def polarity (b : Int) :=
  actionsAtFour.filter (fun z => decide ((-1+tint false 4 1 z)%2=b))

local instance : DecidableEq Mix := instDecidableEqOfLawfulBEq
theorem multiplicitiesFour :
    (polarity 0).length=6 ∧
    (polarity 0).take 5=(List.range 5).map Sum.inl ∧
    (polarity 1).length=6 ∧
    (polarity 1).head?=some (.inr ((1,(1,0,false),false),false)) := by
  decide +kernel

theorem nextIndex (m : Int) (h : m< -1) (s : special false (m%5)) :
    m≤ -3 ∧ T (-3)=12 ∧ T (-3)≤T m := by
  unfold special at s
  have g := Int.mul_nonneg (show 0≤ -3-m by simp at s;omega) (show 0≤4-m by omega)
  unfold T;grind

#print axioms pairs
#print axioms residueFive
#print axioms residueSeven
#print axioms endcalc
#print axioms middle
#print axioms multiplicitiesFour
#print axioms nextIndex
end OPAC.Port.Audit
