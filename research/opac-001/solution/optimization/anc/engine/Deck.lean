import Std
namespace OPAC.Engine
structure Key where
  w : Nat
  paired : Bool
  deriving Repr, DecidableEq
structure Block where
  i : Int
  bent : Bool
  count : Nat
  fixed : Nat
  deriving Repr
def get (a : List Nat) (i : Nat) := a[i]?.getD 0
def mass (a : List Nat) (i : Int) : Int :=
  if i=0 then ↑(get a 0+2*get a 1) else ↑(get a (i.natAbs+1))
def coeff (P : Int → Int) (h : Nat) : Nat → Int → Int × Nat
| 0,_ => (0,0)
| k+1,i =>
  let v := coeff P h k (i-(2*(h:Int)+1))
  (P (i-h)-P (i-h-1)+v.1,2+v.2)
theorem probes (P : Int → Int) (h k : Nat) (i : Int) :
    (coeff P h k i).2=2*k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp [coeff,ih];omega

def make (a : List Nat) (n h : Nat) (i : Int) :=
  let B := fun j => if Int.natAbs j ≤ n then coeff (mass a) h (2*n+1) j else (0,0)
  let s := get a 0
  let d := fun j (x : Int) => max (-x) (if j=(0:Int) then max 0 (((s:Int)-x+1)/2) else 0)
  let x := B i
  let y := B (i-1)
  let z := B (i+1)
  let D := d i x.1
  let C := x.1+D-d (i-1) y.1-d (i+1) z.1
  let c := C.toNat
  let b := D.toNat
  let f := if i=0 then c%2+min (c-c%2) (s-c%2-b%2) else 0
  let g := if i=0 then s-f else 0
  ([Block.mk i false c f,Block.mk i true b g],
   (x.2+y.2+z.2+1)*(2*a.length+4)+1)
def deck (a : List Nat) (n h : Nat) :=
  let l := (List.range (2*n+3)).map fun (j : Nat) => make a n h ((j:Int)-n-1)
  (l.flatMap Prod.fst,(l.map Prod.snd).sum)
def setup (n : Nat) := (2*n+3)*((6*(2*n+1)+1)*(2*(n+2)+4)+1)
theorem rowCost (a : List Nat) (n h : Nat) (i : Int) (l : a.length=n+2) :
    (make a n h i).2 ≤ (6*(2*n+1)+1)*(2*(n+2)+4)+1 := by
  simp only [make,l]
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_right
  (repeat' split) <;> simp only [probes] <;> omega
theorem built (a : List Nat) (n h : Nat) (l : a.length=n+2) :
    (deck a n h).1.length=2*(2*n+3) ∧ (deck a n h).2≤setup n := by
  suffices ∀ r : List Nat,
    let t := r.map fun (j : Nat) => make a n h ((j:Int)-n-1)
    (t.flatMap Prod.fst).length=2*r.length ∧
    (t.map Prod.snd).sum≤r.length*((6*(2*n+1)+1)*(2*(n+2)+4)+1) by
    simpa only [List.length_range,deck,setup] using this (List.range (2*n+3))
  intro r
  induction r with
  | nil => simp
  | cons j r ih =>
    simp only [List.map_cons,List.flatMap_cons,List.length_append,List.length_cons,
      List.sum_cons,Nat.succ_mul r.length]
    obtain ⟨p,q⟩ := ih
    have u := rowCost a n h ((j:Int)-n-1) l
    constructor
    · rw [p];simp [make];omega
    · rw [Nat.add_comm];apply Nat.add_le_add <;> assumption

def atWeight (h : Nat) (b : Block) (w : Int) :=
  let r := (w-b.i+h)%(2*(h:Int)+1)
  b.i + (if b.bent && r=0 then (h:Int)+1 else if b.bent && r=2*(h:Int) then -(h:Int)-1 else r-h)
def capacity (h : Nat) (k : Key) (b : Block) :=
  if atWeight h b k.w ≠ k.w then 0 else
  if k.w≠0 then b.count else
  if !k.paired then b.fixed else
  if b.i>0 then b.count else if b.i=0 then (b.count-b.fixed)/2 else 0

def findBlock (h : Nat) (k : Key) : List Block → Nat → Option (Block × Nat) × Nat
| [],_ => (none,1)
| b::l,j =>
  let m := capacity h k b
  if j<m then (some (b,j),1) else
  let t := findBlock h k l (j-m)
  (t.1,t.2+1)
def offsetOf (h : Nat) (k : Key) (i : Int) (bent : Bool) : List Block → Nat × Nat
| [] => (0,1)
| b::l =>
  if i=b.i ∧ bent=b.bent then (0,1) else
  let t := offsetOf h k i bent l
  (capacity h k b+t.1,t.2+1)
theorem scans (h : Nat) (k : Key) (i : Int) (bent : Bool) (l : List Block) (j : Nat) :
    (findBlock h k l j).2≤l.length+1 ∧ (offsetOf h k i bent l).2≤l.length+1 := by
  induction l generalizing j with
  | nil => simp [findBlock,offsetOf]
  | cons b l ih =>
    obtain ⟨p,q⟩ := ih (j-capacity h k b)
    simp only [findBlock,offsetOf,List.length_cons]
    (repeat' split) <;> dsimp only <;> omega

structure Place where
  key : Key
  rev : Bool
  idx : Nat
  deriving Repr, DecidableEq

def canonical (b : Block) (w : Int) (a : Nat) :=
  let rev := decide (w<0 ∨ (w=0 ∧ (b.i<0 ∨ (b.i=0 ∧ b.fixed≤a ∧ (a-b.fixed)%2=1))))
  let i := if rev then -b.i else b.i
  let z := if rev ∧ b.i=0 ∧ b.fixed≤a then
    (if (a-b.fixed)%2=0 then a+1 else a-1) else a
  let k := Key.mk w.natAbs (decide (w=0 ∧ (i≠0 ∨ b.fixed≤z)))
  let t := if k.paired ∧ i=0 then (z-b.fixed)/2 else z
  (k,rev,i,t)

def target (h : Nat) (forward : Bool) (x : Place) (b : Block) (j : Nat) :=
  let a := if x.key.w=0 ∧ x.key.paired ∧ b.i=0 then b.fixed+2*j else j
  let w := atWeight h b ((x.key.w:Int)+(if forward != x.rev then 1 else -1))
  canonical b w a

def turn (h : Nat) (l : List Block) (forward : Bool) (x : Place) (b : Block) (j : Nat) :=
  let t := target h forward x b j
  let u := offsetOf h t.1 t.2.2.1 b.bent l
  (Place.mk t.1 (t.2.1 != x.rev) (u.1+t.2.2.2),u.2+1)

def move (h : Nat) (l : List Block) (forward : Bool) (x : Place) :=
  let t := findBlock h x.key l x.idx
  match t.1 with
  | none => (none,t.2+1)
  | some (b,j) =>
    let r := turn h l forward x b j
    (some r.1,t.2+r.2)

theorem turnCost (h : Nat) (l : List Block) (f : Bool) (x : Place) (b : Block) (j : Nat) :
    (turn h l f x b j).2≤l.length+2 := by
  have u : ∀ k i, (offsetOf h k i b.bent l).2+1≤l.length+2 :=
    fun k i => Nat.succ_le_succ (scans h k i b.bent l 0).2
  unfold turn
  dsimp only
  apply u
theorem moveCost (h : Nat) (l : List Block) (f : Bool) (x : Place) :
    (move h l f x).2≤2*l.length+3 := by
  have a := (scans h x.key 0 false l x.idx).1
  unfold move
  dsimp only
  split
  · dsimp only;omega
  · rename_i b j _
    have u := turnCost h l f x b j
    dsimp only;omega
#print axioms built
#print axioms moveCost
end OPAC.Engine
