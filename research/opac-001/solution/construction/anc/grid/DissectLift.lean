import Dissect
namespace OPAC.Dissect
open Lattice (D Q)
open Slot
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem heightMod (f : Bool) (a b p : Int) :
    height f (a%p) (b%p)%p=height f a b%p := by
  cases f <;> simp only [height, ↓reduceIte, Bool.false_eq_true, Q,D,
    Int.add_emod,Int.mul_emod,Int.emod_emod]

theorem negMod (a p : Int) : (-a)%p=(0-a%p)%p := by
  rw [show -a=0-a by omega]
  simp only [Int.sub_emod, Int.emod_emod]

theorem faceMod (p g r : Int) (f : Bool) (a b i : Int) :
    face p g r f (a%p) (b%p) i=face p g r f a b i := by
  simp only [face,tagCoeff,Tiles.degree,d,e,negMod,
    Int.add_emod,Int.sub_emod,Int.mul_emod,Int.emod_emod]

theorem selectMod (p r : Int) (slot : Slot) (f : Bool) (a b i : Int)
    (hp : p=5 ∨ p=7) :
    selected p r slot f (a%p) (b%p) i=selected p r slot f a b i := by
  rcases hp with rfl|rfl <;> cases slot <;>
    simp only [selected, special, axis5, axis7, show (5:Int)≠7 by decide, ↓reduceIte,
      Int.add_emod, Int.sub_emod, Int.mul_emod, Int.emod_emod]

theorem lift (n : Nat) (g r : Int) (slot : Slot) (h : All n g r slot)
    (hn : n=5 ∨ n=7) (f : Bool) (a b : Int)
    (he : height f a b % n = energy n r slot % n) (i : Fin n) :
    Correct n g r slot f a b i.val := by
  have hn' : 0<n := by omega
  have H := h f (res n a hn') (res n b hn') (by simp only [res_val,heightMod,he]) i
  have np : (n:Int)=5 ∨ (n:Int)=7 := by omega
  simp only [Correct, res_val, numerator, diff, faceMod, selectMod _ _ _ _ _ _ _ np] at H
  exact H

-- A signed row may contain either form.  The weight is any integer.
structure Point where
  isD : Bool
  a : Int
  b : Int
  wt : Int

def coeff (rows : List Point) (func : Point → Int) :=
  (rows.map fun l => l.wt * func l).sum

def inSlot (p r : Int) (slot : Slot) (l : Point) : Prop :=
  height l.isD l.a l.b % p = energy p r slot % p

def sign (l : Point) : Int := if l.isD then -1 else 1

def full (p g r i : Int) (l : Point) :=
  diff (numerator p g r l.isD l.a l.b) i

def simple (p r : Int) (slot : Slot) (i : Int) (l : Point) :=
  diff (selected p r slot l.isD l.a l.b) i

theorem superpose (n : Nat) (g r : Int) (slot : Slot) (h : All n g r slot)
    (hn : n=5 ∨ n=7) (rows : List Point)
    (he : ∀ l ∈ rows, inSlot n r slot l) (i : Fin n) :
    coeff rows (full n g r i.val) = coeff rows (simple n r slot i.val)
     + coeff rows sign * diff (background n r slot) i.val := by
  induction rows with
  | nil => simp [coeff]
  | cons l ls ih =>
    have w : full n g r i.val l =
      simple n r slot i.val l + sign l * diff (background n r slot) i.val :=
      lift n g r slot h hn l.isD l.a l.b (he l (by simp)) i
    specialize ih (fun y hy => he y (by simp [hy]))
    simp only [coeff,List.map_cons,List.sum_cons,w] at *
    grind
