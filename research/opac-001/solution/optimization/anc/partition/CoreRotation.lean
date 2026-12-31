import CoreCorollary
namespace OPAC.Core.Frozen
open List

def turn (row : Shape → List Shape) (x : Shape) : Shape :=
  ((row x)[((row x).idxOf x+1)%5]?).getD x

def turns (row : Shape → List Shape) : Nat → Shape → Shape
| 0,x => x
| n+1,x => turn row (turns row n x)

theorem five {l : List Shape} (b : Balanced stamp l) : l.length=5 := by
  obtain ⟨s,h⟩ := b
  rw [←List.length_map stamp,h]
  rfl

theorem slot {l : List Shape} {s : Key} (b : l.map stamp=interval s) {i : Nat}
    (u : i<l.length) : stamp l[i]=(s.1,s.2+i) := by
  have n := five ⟨s,b⟩
  rw [←List.getElem_map stamp]
    
  have k : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases k with rfl|rfl|rfl|rfl|rfl <;> simp [b,interval]
  simpa using u

variable {m : Mask} {row : Shape → List Shape}

theorem turn_at (a : Action m row) {x : Shape} (h : Admissible x)
    {i : Nat} (u : i<(row x).length) :
    turn row (row x)[i] =
      (row x)[(i+1)%5]'(by have := five (a x h).2.1;omega) := by
  obtain ⟨_,b,k,_⟩ := a x h
  have y := (k _ (List.getElem_mem u)).2.2.2
  rw [turn,y,(balancedDistinct b).idxOf_getElem i u,
    List.getElem?_eq_getElem (by have := five b;omega)]
  rfl

theorem orbit (a : Action m row) {x : Shape} (h : Admissible x) (n : Nat) :
    turns row n x=(row x)[((row x).idxOf x+n)%5]'(by have := five (a x h).2.1;omega) := by
  have b := five (a x h).2.1
  have u := List.idxOf_lt_length_iff.mpr (a x h).1
  induction n with
  | zero =>
    simp only [turns,Nat.add_zero,Nat.mod_eq_of_lt (show (row x).idxOf x<5 by omega),List.getElem_idxOf u]
  | succ n ih =>
    rw [turns,ih,turn_at a h]
    congr 1
    omega

theorem exact_period (a : Action m row) {x : Shape} (h : Admissible x) (n : Nat) :
    turns row n x=x ↔ n%5=0 := by
  have b := five (a x h).2.1
  have u := List.idxOf_lt_length_iff.mpr (a x h).1
  rw [orbit a h]
  constructor
  · intro e
    have w := congrArg ((row x).idxOf ·) e
    rw [(balancedDistinct (a x h).2.1).idxOf_getElem] at w
    omega
  · intro e
    have w : ((row x).idxOf x+n)%5=(row x).idxOf x := by omega
    simp only [w]
    exact List.getElem_idxOf u

theorem turn_spec (a : Action m row) {x : Shape} (h : Admissible x) :
    let y := turn row x
    Admissible y ∧ y.sum=x.sum ∧ saved m (encode y).1=saved m (encode x).1 ∧
    bg y=bg x ∧ (crank y=crank x+1 ∨ crank y=crank x-4) := by
  obtain ⟨t,b,g,_⟩ := a x h
  have f := five b
  have u := List.idxOf_lt_length_iff.mpr t
  have v : ((row x).idxOf x+1)%5 < (row x).length := by omega
  have e : turn row x=(row x)[((row x).idxOf x+1)%5] := orbit a h 1
  obtain ⟨j,k,l,_⟩ := g _ (List.getElem_mem v)
  obtain ⟨⟨i,s⟩,p⟩ := b
  have q := slot p u
  have r := slot p v
  rw [List.getElem_idxOf u] at q
  dsimp only
  rw [e]
  refine ⟨j,k,l,?_⟩
  simp only [stamp,Prod.mk.injEq] at q r
  omega

theorem turn_commutes (a : Action m row) {x : Shape} (h : Admissible x)
    {r : Runners} (v : ValidQ r) :
    turn row (replace m r x)=replace m r (turn row x) := by
  have z := (a x h).2.2.2 r v
  have w := (decoded (updateProper m (encoded h).1 v)).1
  change Admissible (replace m r x) at w
  have d := balancedDistinct (a _ w).2.1
  rw [z] at d
  have u := List.idxOf_lt_length_iff.mpr (a x h).1
  have k := d.idxOf_getElem ((row x).idxOf x) (by rw [List.length_map];exact u)
  rw [List.getElem_map,List.getElem_idxOf u] at k
  have b := five (a x h).2.1
  rw [turn,z,k,List.getElem?_map,List.getElem?_eq_getElem (by omega),turn,
    List.getElem?_eq_getElem (by omega)]
  rfl

#print axioms exact_period
#print axioms turn_spec
#print axioms turn_commutes
end OPAC.Core.Frozen
