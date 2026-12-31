import Slice

/-!
The mixed-base expansions of Section 13. Throughout these modules k=1,2
and d=3-k. The coefficient of q^N is represented by the integer n=2*N.
Both signs use their exponent modulo two. In a lattice vertex s indicates
the translated copy and t indicates the second term of the binomial.
-/
namespace OPAC.Mixed
open Lattice (T)
def OK (k : Int) := k=1 ∨ k=2
def d (k : Int) := 3-k
def step (k i : Int) := 2*d k*(i-1)+k*T (d k)
def left (k b : Int) := -k*b
def right (k b : Int) := k*b+k-1
def power (s : Bool) (i : Int) := if s then i-1 else i
def edge (k : Int) (s : Bool) (b : Int) :=
  if s then right k b+1 else left k b
def height (k i b : Int) (t : Bool) :=
  (if k=1 then 3*b*b+b-2*i*i else 6*b*b+4*b-T i) +
  if t then 4*b+2 else 0
-- Include the minus sign from Y=F-H.
def parity (k i b : Int) (t : Bool) :=
  1 + if k=1 then i + (if t then 1 else 0) else b
def cost (k i : Int) (s t : Bool) (b : Int) :=
  height k (power s i) b t - if s then step k i else 0
def shade (k i : Int) (s t : Bool) (b : Int) :=
  parity k (power s i) b t + if s then d k else 0

theorem translate {k : Int} (v : OK k) (i : Int) (s t : Bool) (b : Int) :
    cost k i (!s) t b = cost k i s t b ∧
    shade k i (!s) t b % 2 ≠ shade k i s t b % 2 := by
  rcases v with rfl | rfl <;> cases s <;>
    simp [cost,shade,power,height,parity,step,d,T] <;> grind

theorem width {k : Int} (v : OK k) {b : Int} (h : 0 ≤ b) :
    left k b ≤ right k b := by
  rcases v with rfl | rfl <;> unfold left right <;> omega

theorem heightBound {k i b : Int} {t : Bool} (v : OK k)
    (h : 0 ≤ b) (l : left k b ≤ i) (r : i ≤ right k b) : b ≤ height k i b t := by
  have z := Int.mul_nonneg h h
  have w := Int.mul_nonneg (Int.sub_nonneg.mpr l) (Int.sub_nonneg.mpr r)
  rcases v with rfl | rfl <;> cases t <;>
    simp [left,right,height,T] at w ⊢ <;> grind

inductive Tile where
| zero (m : Int)
| two (m : Int)
| face (s t : Bool) (b : Int)
deriving DecidableEq
namespace Tile

def valid : Tile → Prop
| zero _ | two _ => True
| face _ _ b => 0 ≤ b

def idx (k : Int) : Tile → Int
| zero m => k*m
| two m => k*m+2
| face s _ b => edge k s b

def price (k : Int) : Tile → Int
| zero m => k*T m
| two m => k*T m-2*d k
| face s t b => cost k (edge k s b) s t b

def sign (k : Int) : Tile → Int
| zero m => m
| two m => m+1
| face s t b => shade k (edge k s b) s t b

-- The four rows of the exposed-lattice table, in both directions.
def flip (k : Int) : Tile → Tile
| zero m => if m ≤ 0 then face false false (-m) else face true true (m-1)
| two m => if m ≤ -d k then face false true (-m-d k) else face true false (m+d k-1)
| face false false b => zero (-b)
| face true true b => zero (b+1)
| face false true b => two (-b-d k)
| face true false b => two (b+1-d k)

def good (k : Int) (x : Tile) :=
  valid (flip k x) ∧ flip k (flip k x)=x ∧ idx k (flip k x)=idx k x ∧
  price k (flip k x)=price k x ∧ sign k (flip k x)%2 ≠ sign k x%2

theorem backward {k : Int} {x : Tile} (v : valid x) (g : good k x) :
    good k (flip k x) := by
  obtain ⟨_,a,b,c,e⟩ := g
  rw [good,a]
  exact ⟨v,rfl,b.symm,c.symm,Ne.symm e⟩

set_option maxHeartbeats 1500000 in
theorem faceGood {k : Int} (v : OK k) (s t : Bool) (b : Int) (h : 0 ≤ b) :
    good k (face s t b) := by
  rcases v with rfl | rfl <;> cases s <;> cases t <;>
    simp [good,flip,valid,idx,price,sign,edge,left,right,cost,shade,height,
          parity,power,step,d,T] <;> grind

theorem allGood {k : Int} (v : OK k) (x : Tile) (h : valid x) :
    good k x := by
  cases x with
  | face s t b => exact faceGood v s t b h
  | zero m =>
    by_cases p : m ≤ 0
    · have g := backward (x:=face false false (-m)) (by change 0 ≤ -m; omega)
        (faceGood v _ _ _ (by omega))
      simpa [flip] using g
    · have g := backward (x:=face true true (m-1)) (by change 0 ≤ m-1; omega)
        (faceGood v _ _ _ (by omega))
      simpa [flip] using g
  | two m =>
    by_cases p : m ≤ -d k
    · have g := backward (x:=face false true (-m-d k)) (by change 0 ≤ -m-d k; omega)
        (faceGood v _ _ _ (by omega))
      rw [flip,show -(-m-d k)-d k=m by omega] at g
      exact g
    · have g := backward (x:=face true false (m+d k-1)) (by change 0 ≤ m+d k-1; omega)
        (faceGood v _ _ _ (by omega))
      rw [flip,show m+d k-1+1-d k=m by omega] at g
      exact g

#print axioms allGood
end Tile
end OPAC.Mixed
