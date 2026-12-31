import Deck
import LinkBase
namespace OPAC.Engine
open OPAC.Fibre OPAC.Variation.Perm

theorem same (P : Int → Int) (h k : Nat) (i : Int) :
    coeff P h k i=coefficient P h k i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp [coeff,coefficient,OPAC.Fibre.width,ih]

theorem readB {a : List Nat} {n h : Nat} {B : Int → Int} (f : limit B n)
    (e : mass a=expand h 1 B) (i : Int) :
    (if i.natAbs≤n then coeff (mass a) h (2*n+1) i else (0,0)).1=B i := by
  have u := congrFun (restoredLink f e) i
  unfold OPAC.Variation.Perm.recover at u
  rw [same]
  split
  · rw [ite_eq_right (by omega)] at u;exact u
  · rw [ite_eq_left (by omega)] at u;exact u

theorem defectEq (B : Int → Int) (s i : Int) :
    max (-B i) (if i=0 then max 0 ((s-B i+1)/2) else 0) = defect B s i := by
  unfold defect
  by_cases e : i=0
  · subst i;simp;omega
  simp [e];omega

theorem sizes {a : List Nat} {n h : Nat} {B : Int → Int} (f : limit B n)
    (e : mass a=expand h 1 B) (i : Int) :
    ((make a n h i).1.map Block.count) =
    [(rest B (get a 0) i).toNat,(defect B (get a 0) i).toNat] := by
  simp only [make,List.map_cons,List.map_nil,readB f e,defectEq,rest]

#print axioms sizes
end OPAC.Engine
