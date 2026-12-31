import Tiles

/-! Exact Laurent coefficient arithmetic for the rank dissections.
    Energies in Lattice are doubled. A cyclic coefficient vector is read
    modulo constant vectors by subtracting the coefficient at zero.
    In particular no floating point computation or roots of unity are needed. -/
namespace OPAC.Dissect
open Lattice (Q D T)
open Tiles (degree)
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def e (p a i : Int) : Int := if (i-a)%p = 0 then 1 else 0
def c (p a i : Int) := e p a i + e p (-a) i
def d (p a i : Int) := e p a i - e p (-a) i
def dd (p a b i : Int) := d p b (i-a) - d p b (i+a)

-- Coefficients of the square of the sine matrix.
def square (p r s i : Int) :=
  dd p r s i + dd p (2*r) (2*s) i + if p=7 then dd p (3*r) (3*s) i else 0

theorem sineSeven : ∀ r s : Fin 3, ∀ i : Fin 7,
    square 7 (r.val+1) (s.val+1) i.val =
    if r=s then 1 - 7 * e 7 0 i.val else 0 := by decide +kernel
theorem sineFive : ∀ r s : Fin 2, ∀ i : Fin 5,
    square 5 (r.val+1) (s.val+1) i.val =
    if r=s then 1 - 5 * e 5 0 i.val else 0 := by decide +kernel

-- Cyclic shift by an arbitrary input rank.  Comparing two coefficients
-- eliminates the constant term even before adding arbitrary signed inputs.
def res (n : Nat) (i : Int) (hn : 0 < n) : Fin n :=
  ⟨(i%n).toNat, by have := Int.emod_lt_of_pos i (show 0 < (n:Int) by omega); omega⟩

@[simp] theorem res_val (n : Nat) (i : Int) (hn : 0 < n) :
    ((res n i hn).val:Int) = i%n := by exact Int.toNat_of_nonneg (Int.emod_nonneg i (show (n:Int) ≠ 0 by omega))

def proj (p r s rank i : Int) :=
   square p r s ((i-rank)%p) - square p r s ((-rank)%p)
def mono (p rank i : Int) := e p 0 ((i-rank)%p) - e p 0 ((-rank)%p)

theorem inverseSeven (r s : Fin 3) (rank i : Int) :
    proj 7 (r.val+1) (s.val+1) rank i =
      if r=s then -7 * mono 7 rank i else 0 := by
  have h := sineSeven r s (res 7 (i-rank) (by decide))
  have g := sineSeven r s (res 7 (-rank) (by decide))
  simp [res_val] at h g
  unfold proj mono
  rw [h,g]
  split <;> omega
theorem inverseFive (r s : Fin 2) (rank i : Int) :
    proj 5 (r.val+1) (s.val+1) rank i =
      if r=s then -5 * mono 5 rank i else 0 := by
  have h := sineFive r s (res 5 (i-rank) (by decide))
  have g := sineFive r s (res 5 (-rank) (by decide))
  simp [res_val] at h g
  unfold proj mono
  rw [h,g]
  split <;> omega

-- Use the actual lattice tag degrees from the involution.  The coefficient
-- of d_(kr) z^(-gk)(1-z) z^j is a difference of two translates of d.
def tagCoeff (p g r k j i : Int) :=
  d p (k*r) (i+g*k-j) - d p (k*r) (i+g*k-j-1)

def face (p g r : Int) (definite : Bool) (a b i : Int) :=
  let t := tagCoeff p g r
  let third := t 3 (degree .qp a b) i + t 3 (degree .qm a b) i
  if definite then
    if p=7 then third + 2*t 3 (degree .c a b) i else 0
  else 2 * (t 1 (degree .q a b) i + t 2 (degree .hi a b) i + t 2 (degree .lo a b) i)
    + if p=7 then third else 0

-- 4p times the transposition-averaged contribution of one signed point.
def numerator (p g r : Int) (definite : Bool) (a b i : Int) :=
 -face p g r definite a b i - face p g r definite b a i

def height (definite : Bool) := if definite then D else Q

inductive Slot | purePart | vanishing | mixed
deriving DecidableEq
open Slot
def energy (p r : Int) : Slot → Int
| purePart => if p=7 then 8 else 4
| vanishing => if p=7 then 2 else 0
| mixed => (if p=7 then 8 else 4) - 2*r*r

-- A positive or negative is accepted independently in the axial classes.
def special (p r a b : Int) : Bool :=
  let h := if p=7 then 1 else -1
  decide ((a-h-r)%p=0 ∧ (b-h+r)%p=0)
def axis7 (r a b : Int) : Bool :=
  decide ((a-1)%7=0 ∧ ((b-1-2*r)%7=0 ∨ (b-1+2*r)%7=0))
def axis5 (r a b : Int) : Bool :=
  decide ((a+1)%5=0 ∧ ((b+1-r)%5=0 ∨ (b+1+r)%5=0))

-- The factors of A and B in the last table in section 14.
def cone7 (r i : Int) :=
  if r=1 then 2*e 7 0 i - c 7 1 i else
  if r=2 then c 7 3 i - c 7 2 i else c 7 1 i - c 7 2 i
def axial7 (r i : Int) :=
  if r=1 then c 7 1 i - e 7 0 i else
  if r=2 then -e 7 0 i - c 7 3 i else -c 7 1 i
def pure7 (r i : Int) :=
  if r=1 then e 7 0 i else
  if r=2 then -e 7 0 i - c 7 2 i else -c 7 2 i

-- Transfer the unmarked Q sum to D by subtracting the following
-- background on Q and adding it on D. For p=5, purePart uses Q directly.
def background (p r : Int) (slot : Slot) (i : Int) :=
  if p=7 then match slot with
    | purePart => -4*(dd 7 3 r i + 2*dd 7 3 (2*r) i + dd 7 3 (3*r) i)
    | vanishing => -2*dd 7 3 2 i
    | mixed => -2*(dd 7 3 r i - 2*dd 7 3 (3*r) i)
  else if slot=mixed then
    10*(if r=1 then e 5 0 i else -c 5 1 i)
  else 0

def selected (p r : Int) (slot : Slot) (definite : Bool) (a b i : Int) :=
  if p=7 then match slot with
    | purePart => if definite then 28*pure7 r i else 0
    | vanishing => 0
    | mixed => if definite then
         if axis7 r a b || axis7 r b a then 14*axial7 r i else 0
      else if special 7 r a b || special 7 r b a then 14*cone7 r i else 0
  else match slot with
    | purePart => if definite then 0 else
         20*(if r=1 then e 5 0 i else -c 5 1 i)
    | vanishing => 0
    | mixed => if definite then
         if axis5 r a b || axis5 r b a then background 5 r mixed i else 0
      else if special 5 r a b || special 5 r b a then 10*dd 5 2 (2*r) i else 0

def diff (f : Int → Int) (i : Int) := f i - f 0

def Correct (p g r : Int) (slot : Slot) (definite : Bool) (a b i : Int) : Prop :=
  diff (numerator p g r definite a b) i =
  diff (selected p r slot definite a b) i +
   (if definite then -1 else 1) * diff (background p r slot) i

instance (p g r : Int) (slot : Slot) (definite : Bool) (a b i : Int) :
  Decidable (Correct p g r slot definite a b i) := by unfold Correct; infer_instance

def All (n : Nat) (g r : Int) (slot : Slot) :=
  ∀ f : Bool, ∀ a b : Fin n,
    height f a.val b.val % n = energy n r slot % n →
      ∀ i : Fin n, Correct n g r slot f a.val b.val i.val
instance (n : Nat) (g r : Int) (slot : Slot) : Decidable (All n g r slot) := by
  unfold All; infer_instance

theorem sevenMixed : ∀ r : Fin 3, All 7 4 (r.val+1) mixed := by decide +kernel
theorem sevenPure : ∀ r : Fin 3, All 7 4 (r.val+1) purePart := by decide +kernel
theorem sevenZero : All 7 4 1 vanishing := by decide +kernel
theorem fiveMixed : ∀ r : Fin 2, All 5 3 (r.val+1) mixed := by decide +kernel
theorem fivePure : ∀ r : Fin 2, All 5 3 (r.val+1) purePart := by decide +kernel
theorem fiveZero : All 5 3 1 vanishing := by decide +kernel
