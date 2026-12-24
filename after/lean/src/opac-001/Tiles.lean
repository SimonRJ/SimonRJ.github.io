import Lattice
namespace OPAC.Tiles
open Lattice (D Q T shift)
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000
inductive Tag where
| q | hi | lo | c | dp | qp | dm | qm
deriving DecidableEq, Repr
open Tag

def family : Tag → Int
| q => 1
| hi | lo => 2
| _ => 3

def degree : Tag → Int → Int → Int
| q,a,b => a-b
| hi,a,b => a+2*b+1
| lo,a,b => -a-2*b
| c,a,b => 1+3*(a-b)
| dp,a,b | qp,a,b => 2+3*(a+b)
| dm,a,b | qm,a,b => -3*(a+b)

def cone (a b : Int) := (0≤a ∧ 0≤b) ∨ (a<0 ∧ b<0)
def definite : Tag → Bool
| c | dp | dm => true
| _ => false

def legal (t : Tag) (a b : Int) (d : Bool) :=
  (d=false ∨ t=c) ∧ (definite t=true ∨ cone a b)

def height (t : Tag) (a b : Int) := if definite t then D a b else Q a b
def parity (t : Tag) (a b : Int) :=
  a+b + (if definite t then 1 else if a<0 then 0 else 1)

inductive Tile where
| zero (k m : Int) (d : Bool)
| two (k m : Int) (d : Bool)
| face (s : Bool) (t : Tag) (a b : Int) (d : Bool)
deriving DecidableEq, Repr
open Tile
def valid : Tile → Prop
| zero k _ d | two k _ d => (k=1 ∨ k=2 ∨ k=3) ∧ (d=false ∨ k=3)
| face _ t a b d => legal t a b d

def kind : Tile → Int
| zero k _ _ | two k _ _ => k
| face _ t _ _ _ => family t

def idx : Tile → Int
| zero k m _ => k*m
| two k m _ => k*m+2
| face s t a b _ => degree t a b - (if s then family t*family t-3 else 0)

def energy : Tile → Int
| zero _ m _ => T m
| two _ m _ => T m - 2
| face s t a b d => height t a b - (if s then shift (family t) (idx (face s t a b d)) else 0)

def color : Tile → Int
| zero _ m _ => m
| two _ m _ => m+1
| face s t a b _ => parity t a b + (if s then family t else 0)

def flip : Tile → Tile
| zero k m d =>
  if k=1 then
    if m≤0 then face false q 0 (-m) false
    else if m=1 then two 1 (-1) false else face true q (-1) (1-m) false
  else if k=2 then
    if m≤0 then face false lo 0 (-m) false else face true lo (-1) (-m) false
  else if m<0 ∨ (m=0 ∧ d=false) then
    if d then face false qm (-m) 0 false else face false qm 0 (-m) false
  else if d then face true qm (-m-1) (-1) false else face true qm (-1) (-m-1) false
| two k m d =>
  if k=1 then
    if m≤ -2 then face false q (m+1) (-1) false
    else if m= -1 then zero 1 1 false else face true q m 0 false
  else if k=2 then
    if m< -1 then face false hi (-1) (m+1) false else face true hi 0 (m+1) false
  else if m< -2 ∨ (m= -2 ∧ d=false) then
    if d then face false qp (m+1) (-1) false else face false qp (-1) (m+1) false
  else if d then face true qp (m+2) 0 false else face true qp 0 (m+2) false
| face false q a b d =>
  if a=0 then zero 1 (-b) false else if b= -1 then two 1 (a-1) false
  else face true q (a-1) (b+1) d
| face true q a b d =>
  if a= -1 then zero 1 (1-b) false else if b=0 then two 1 a false
  else face false q (a+1) (b-1) d
| face false hi a b d =>
  if a= -1 then two 2 (b-1) false else face true hi (a+1) b d
| face true hi a b d =>
  if a=0 then two 2 (b-1) false else face false hi (a-1) b d
| face false lo a b d =>
  if a=0 then zero 2 (-b) false else face true lo (a-1) b d
| face true lo a b d =>
  if a= -1 then zero 2 (-b) false else face false lo (a+1) b d
| face false qm a b d =>
  if a=0 ∨ b=0 then zero 3 (-a-b) (decide (a≠0)) else face true qm (a-1) (b-1) d
| face true qm a b d =>
  if a= -1 ∨ b= -1 then zero 3 (-a-b-2) (decide (b= -1)) else face false qm (a+1) (b+1) d
| face false qp a b d =>
  if a= -1 ∨ b= -1 then two 3 (a+b) (decide (a≠ -1)) else face true qp (a+1) (b+1) d
| face true qp a b d =>
  if a=0 ∨ b=0 then two 3 (a+b-2) (decide (b=0)) else face false qp (a-1) (b-1) d
| face false c a b d => face true c (a+1) (b-1) d
| face true c a b d => face false c (a-1) (b+1) d
| face false dp a b d => face true dp (a+1) (b+1) d
| face true dp a b d => face false dp (a-1) (b-1) d
| face false dm a b d => face true dm (a-1) (b-1) d
| face true dm a b d => face false dm (a+1) (b+1) d

def correct (x : Tile) := valid (flip x) ∧ flip (flip x)=x ∧ kind (flip x)=kind x ∧
  idx (flip x)=idx x ∧ energy (flip x)=energy x ∧ color (flip x)%2 ≠ color x%2

macro "tile_simp" : tactic => `(tactic|
  simp [valid,correct,flip,kind,family,idx,degree,energy,shift,height,D,Q,T,color,parity,legal,definite,cone] at *)

theorem z1 (m : Int) : correct (zero 1 m false) := by
  unfold correct
  rw [flip]
  simp only [ite_true]
  split
  · tile_simp; grind
  · split <;> tile_simp <;> grind

macro "ports" : tactic => `(tactic| (
  unfold correct
  rw [flip]
  simp only [show ¬(2:Int)=1 by decide,show ¬(3:Int)=1 by decide,show ¬(3:Int)=2 by decide,ite_true,ite_false]
  split <;> try split
  all_goals tile_simp <;> grind))

theorem z2 (m : Int) : correct (zero 2 m false) := by ports
theorem z3 (m : Int) (d : Bool) : correct (zero 3 m d) := by cases d <;> ports
theorem t1 (m : Int) : correct (two 1 m false) := by ports
theorem t2 (m : Int) : correct (two 2 m false) := by ports
theorem t3 (m : Int) (d : Bool) : correct (two 3 m d) := by cases d <;> ports

macro "faceProof" : tactic => `(tactic| (
  unfold correct
  rw [flip]
  try split <;> try split
  all_goals tile_simp <;> grind))
theorem vqfalse (a b : Int) (d : Bool) (h : legal q a b d) :
    correct (face false q a b d) := by faceProof
theorem vqtrue (a b : Int) (d : Bool) (h : legal q a b d) :
    correct (face true q a b d) := by faceProof
theorem vhifalse (a b : Int) (d : Bool) (h : legal hi a b d) :
    correct (face false hi a b d) := by faceProof
theorem vhitrue (a b : Int) (d : Bool) (h : legal hi a b d) :
    correct (face true hi a b d) := by faceProof
theorem vlofalse (a b : Int) (d : Bool) (h : legal lo a b d) :
    correct (face false lo a b d) := by faceProof
theorem vlotrue (a b : Int) (d : Bool) (h : legal lo a b d) :
    correct (face true lo a b d) := by faceProof
theorem vqmfalse (a b : Int) (d : Bool) (h : legal qm a b d) :
    correct (face false qm a b d) := by faceProof
theorem vqmtrue (a b : Int) (d : Bool) (h : legal qm a b d) :
    correct (face true qm a b d) := by faceProof
theorem vqpfalse (a b : Int) (d : Bool) (h : legal qp a b d) :
    correct (face false qp a b d) := by faceProof
theorem vqptrue (a b : Int) (d : Bool) (h : legal qp a b d) :
    correct (face true qp a b d) := by faceProof
theorem vcfalse (a b : Int) (d : Bool) (_h : legal c a b d) :
    correct (face false c a b d) := by faceProof
theorem vctrue (a b : Int) (d : Bool) (_h : legal c a b d) :
    correct (face true c a b d) := by faceProof
theorem vdpfalse (a b : Int) (d : Bool) (h : legal dp a b d) :
    correct (face false dp a b d) := by faceProof
theorem vdptrue (a b : Int) (d : Bool) (h : legal dp a b d) :
    correct (face true dp a b d) := by faceProof
theorem vdmfalse (a b : Int) (d : Bool) (h : legal dm a b d) :
    correct (face false dm a b d) := by faceProof
theorem vdmtrue (a b : Int) (d : Bool) (h : legal dm a b d) :
    correct (face true dm a b d) := by faceProof

theorem allTiles (x : Tile) (v : valid x) : correct x := by
  cases x with
  | zero k m d =>
    obtain ⟨h,t⟩ := v
    rcases h with rfl|rfl|rfl
    · rw [show d=false by grind];exact z1 _
    · rw [show d=false by grind];exact z2 _
    · exact z3 _ _
  | two k m d =>
    obtain ⟨h,t⟩ := v
    rcases h with rfl|rfl|rfl
    · rw [show d=false by grind];exact t1 _
    · rw [show d=false by grind];exact t2 _
    · exact t3 _ _
  | face s t a b d =>
    cases t <;> cases s
    · exact vqfalse _ _ _ v
    · exact vqtrue _ _ _ v
    · exact vhifalse _ _ _ v
    · exact vhitrue _ _ _ v
    · exact vlofalse _ _ _ v
    · exact vlotrue _ _ _ v
    · exact vcfalse _ _ _ v
    · exact vctrue _ _ _ v
    · exact vdpfalse _ _ _ v
    · exact vdptrue _ _ _ v
    · exact vqpfalse _ _ _ v
    · exact vqptrue _ _ _ v
    · exact vdmfalse _ _ _ v
    · exact vdmtrue _ _ _ v
    · exact vqmfalse _ _ _ v
    · exact vqmtrue _ _ _ v
#print axioms allTiles
end OPAC.Tiles
