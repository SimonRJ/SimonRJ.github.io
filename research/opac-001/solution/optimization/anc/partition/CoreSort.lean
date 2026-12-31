import CoreEnum
namespace OPAC.Core
abbrev Key := Int × Int

def lower (x y : Key) := decide (x.1<y.1 ∨ (x.1=y.1 ∧ x.2≤y.2))
def join : Nat → List Key → List Key → List Key
| 0,l,r => l++r
| _+1,[],r => r
| _+1,l,[] => l
| f+1,a::l,b::r => if lower a b then a::join f l (b::r) else b::join f (a::l) r

def sort : Nat → List Key → List Key
| 0,l => l
| _+1,[] => []
| _+1,[x] => [x]
| f+1,x::y::l =>
  let z := x::y::l
  let k := z.length
  join k (sort f (z.take (k/2))) (sort f (z.drop (k/2)))

theorem joinPerm (f : Nat) (xs ys : List Key) : (join f xs ys).Perm (xs++ys) := by
  induction f generalizing xs ys with
  | zero => simp [join]
  | succ f ih =>
    cases xs with
    | nil => simp [join]
    | cons a l =>
      cases ys with
      | nil => simp [join]
      | cons b r =>
        rw [join]
        split
        · exact (ih l (b :: r)).cons a
        · exact ((ih (a::l) r).cons b).trans List.perm_middle.symm

theorem sortPerm (f : Nat) (l : List Key) : (sort f l).Perm l := by
  induction f generalizing l with
  | zero => simp [sort]
  | succ f ih =>
    match l with
    | [] => simp [sort]
    | [x] => simp [sort]
    | x :: y :: l =>
      rw [sort]
      apply List.Perm.trans (joinPerm _ _ _)
      exact ((ih _).append (ih _)).trans (by rw [List.take_append_drop])

def order (l : List Key) := sort 13 l

theorem permOfOrder {l r : List Key} (h : order l = order r) : l.Perm r := by
  exact (sortPerm 13 l).symm.trans (h.symm ▸ (sortPerm 13 r) : (order l).Perm r)

end OPAC.Core
