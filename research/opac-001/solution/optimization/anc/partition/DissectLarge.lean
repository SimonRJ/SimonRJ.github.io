import DissectRange

/-! Inject all deficits outside the normalized cube into unused tickets
with b-d=1 and auxiliary partition size at least six. The second part
distinguishes the changed coordinate. -/
namespace OPAC.Core.Charges.Comp.LP

namespace Far
inductive Axis | a | c | e
deriving DecidableEq

def read (z : Five) : Axis → Int
| .a => z.a
| .c => z.c
| .e => z.e

def dist (p : Bool) (z : Obj) (i : Axis) := read z.1 i-center p z

def choose (p : Bool) (z : Obj) : Axis :=
  if -3≤dist p z .a ∧ dist p z .a≤3 then
    if -3≤dist p z .c ∧ dist p z .c≤3 then .e else .c
  else .a

theorem far (p : Bool) (z : Obj) (h : ¬near p z) :
    dist p z (choose p z) ≤ -4 ∨ 4≤dist p z (choose p z) := by
  unfold near at h
  unfold choose
  split <;> (try split) <;> simp only [dist,read] at * <;> omega

def mark (n : Nat) : Axis → Shape
| .a => [n]
| .c => [n-1,1]
| .e => [n-3,3]

def axis : Shape → Axis
| [_,1] => .c
| [_,3] => .e
| _ => .a

theorem axisMark (n : Nat) (i : Axis) : axis (mark n i)=i := by cases i <;> rfl

theorem marked (n : Nat) (h : 6≤n) (i : Axis) :
    IsPart (mark n i) ∧ (mark n i).sum=n ∧ ∀ w, Odd.missing 1 w (mark n i) := by
  constructor
  · cases i <;> simp [mark,IsPart,width,Valid] <;> omega
  constructor
  · cases i <;> simp [mark] <;> omega
  intro w
  apply Odd.noRoute (by decide)
  · cases i <;> simp [mark] <;> omega
  intro z t _ _ q
  have ht : (Crank.add t 2).length=t.length+2 := by simp [Crank.add]
  have y : Crank.add t 2=mark n i := congrArg Prod.snd q
  rw [y] at ht
  cases i <;> cases t <;> simp [mark,Crank.add] at ht y <;> omega

def size (p plus : Bool) (y : Int) :=
  if plus then 2*y-(if p then 1 else 2) else -2*y-(if p then 1 else 0)

def moved (p plus : Bool) (i : Axis) (z : Five) : Five :=
  let b := -z.b + (if p=plus then 1 else 0)
  let v := if plus then -1 else 1
  ⟨z.a+(if i=.a then v else 0),b,z.c+(if i=.c then v else 0),b-1,
    z.e+(if i=.e then v else 0)⟩

def undo (p plus : Bool) (i : Axis) (w : Five) : Five :=
  let b := -w.b + (if p=plus then 1 else 0)
  let v := if plus then 1 else -1
  ⟨w.a+(if i=.a then v else 0),b,w.c+(if i=.c then v else 0),b+1,
    w.e+(if i=.e then v else 0)⟩

theorem moveD (p plus : Bool) (i : Axis) (z : Five) : Odd.D (moved p plus i z)=1 := by
  unfold Odd.D moved;dsimp;omega

theorem moveBG (p plus : Bool) (i : Axis) (z : Five) (h : Odd.D z= -1) :
    bg p true (moved p plus i z)=bg (!p) true z := by
  unfold Odd.D at h
  cases p <;> cases plus <;> cases i <;> simp [bg,moved,pol] <;> omega

theorem moveEnergy (p plus : Bool) (i : Axis) (z : Obj) (h : Odd.D z.1= -1) :
    (moved p plus i z.1).energy+2*size p plus (dist p z i)=z.1.energy+1 := by
  have e : z.1.d=z.1.b+1 := by unfold Odd.D at h;omega
  cases p <;> cases plus <;> cases i <;>
    simp [Five.energy,Five.sq,Five.sum,moved,size,dist,read,center,pol,e] <;> grind

theorem undoMove (p plus : Bool) (i : Axis) (z : Five) (h : Odd.D z= -1) :
    undo p plus i (moved p plus i z)=z := by
  cases z;unfold Odd.D at h
  cases p <;> cases plus <;> cases i <;> simp [moved,undo] at * <;> omega

def positive (p : Bool) (i : Axis) (w : Five) := decide (pol p*w.d<read w i)

theorem recoverSign (p : Bool) (i : Axis) (z : Obj) (h : dist p z i≤ -4 ∨ 4≤dist p z i) :
    let plus := decide (0<dist p z i)
    positive p i (moved p plus i z.1)=plus := by
  dsimp only
  have a (plus : Bool) : read (moved p plus i z.1) i=read z.1 i+(if plus then -1 else 1) := by
    cases i <;> simp [moved,read]
  rw [positive,a]
  cases p <;> rcases h with l|r <;>
    simp [dist,center,pol,moved] at * <;> grind

end Far
open Far

def large (p : Bool) (z : Obj) : Ticket :=
  let i := choose p z
  let y := dist p z i
  let plus := decide (0<y)
  (0,moved p plus i z.1,mark (Far.size p plus y).toNat i)

theorem large_spec (p e : Bool) (z : Obj) (d : deficit z) (n : ¬near p z) :
    unused p e (bg (!p) true z.1) (wt z+1) (large p z) ∧ farMark (large p z) := by
  let i := choose p z
  let y := dist p z i
  let plus := decide (0<y)
  let m := Far.size p plus y
  have h : 6≤m := by
    have f : y≤ -4 ∨ 4≤y := far p z n
    unfold m plus Far.size
    cases p <;> rcases f with a|b <;> simp <;> grind
  obtain ⟨v,s,u⟩ := marked m.toNat (by omega) i
  have r := moveD p plus i z.1
  have j := moveBG p plus i z.1 d.1
  have q : (moved p plus i z.1).energy+2*m=z.1.energy+1 := moveEnergy p plus i z d.1
  change unused p e _ _ (0,moved p plus i z.1,mark m.toNat i) ∧
    farMark (0,moved p plus i z.1,mark m.toNat i)
  simp only [unused,farMark,ite_true,ValidObj,wt,d.2,List.sum_nil,s,r,j]
  refine ⟨⟨⟨v,trivial,by omega⟩,?_⟩,trivial,trivial,by omega⟩
  intro x xval _
  apply Odd.notImage _ xval
  rw [r];exact u _

def recoverLarge (p : Bool) (t : Ticket) : Obj :=
  let i := axis t.2.2
  (undo p (Far.positive p i t.2.1) i t.2.1,[])

theorem large_left (p : Bool) (z : Obj) (d : deficit z) (n : ¬near p z) :
    recoverLarge p (large p z)=z := by
  simp only [recoverLarge,large,axisMark,recoverSign p _ _ (far p z n),undoMove p _ _ _ d.1]
  exact Prod.ext rfl d.2.symm

theorem large_inj (p : Bool) (x y : Obj) (d : deficit x) (b : ¬near p x)
    (u : deficit y) (c : ¬near p y) (q : large p x=large p y) : x=y := by
  exact (large_left p x d b).symm.trans ((congrArg (recoverLarge p) q).trans (large_left p y u c))

#print axioms large_spec
#print axioms large_inj
end OPAC.Core.Charges.Comp.LP
