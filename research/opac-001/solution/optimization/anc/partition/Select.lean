import Matching
namespace OPAC.Pick
open Std
variable {X A B I : Type}
def unique [DecidableEq X] : List X → List X
| [] => []
| a::l => if a∈l then unique l else a::unique l
@[simp] theorem memUnique [DecidableEq X] (x : X) (l : List X) : x ∈ unique l ↔ x∈l := by
  induction l with
  | nil => simp [unique]
  | cons a l ih => rw [unique];split <;> simp [ih] <;> grind
theorem noRepeat [DecidableEq X] (l : List X) : (unique l).Nodup := by
  induction l with
  | nil => exact .nil
  | cons a l ih => rw [unique];split <;> simp_all

def sortBy [DecidableEq X] (key : X → List Int) (l : List X) :=
  (unique l).mergeSort (fun x y => (compare (key x) (key y)).isLE)
theorem sortedEq [DecidableEq X] (key : X → List Int)
    (inj : ∀ x y, key x=key y → x=y) (l r : List X) (m : ∀ x, x∈l ↔ x∈r) :
    sortBy key l=sortBy key r := by
  let le := fun x y => (compare (key x) (key y)).isLE
  have pw := List.pairwise_mergeSort (le:=le) (fun _ _ _ => TransOrd.isLE_trans)
    (by intro x y;unfold le;rw [OrientedOrd.eq_swap (a:=key x) (b:=key y)]
        cases compare (key y) (key x) <;> rfl)
  apply List.Perm.eq_of_pairwise _ (pw _) (pw _)
  · apply (List.mergeSort_perm _ _).trans
    apply List.Perm.trans _ (List.mergeSort_perm _ _).symm
    exact (List.perm_ext_iff_of_nodup (noRepeat _) (noRepeat _)).mpr (by simpa)
  · intro x y _ _ a b
    apply inj;apply LawfulEqOrd.compare_eq_iff_eq.mp
    unfold le at a b
    rw [OrientedOrd.eq_swap (a:=key y) (b:=key x)] at b
    cases e : compare (key x) (key y) <;> simp [e] at *

-- Include each candidate first, backtracking only if extension fails.
def seek (rel : X → X → Bool) (ok : List X → Bool) (eligible : X → Bool) : List X → Option (List X)
| [] => if ok [] then some [] else none
| a::l =>
  if eligible a then
    match seek rel (fun u => ok (a::u)) (fun x => eligible x && rel a x) l with
    | some u => some (a::u)
    | none => seek rel ok eligible l
  else seek rel ok eligible l

theorem sound (rel : X → X → Bool) (ok : List X → Bool) (eligible : X → Bool)
    (l u : List X) (w : seek rel ok eligible l=some u) :
    u ⊆ l ∧ ok u=true := by
  induction l generalizing ok eligible u with
  | nil => simp [seek] at w;grind
  | cons a l ih =>
    rw [seek] at w
    split at w
    · split at w
      · rename_i v e
        obtain ⟨s,t⟩ := ih _ _ _ e
        cases w;exact ⟨List.cons_subset_cons _ s,t⟩
      · obtain ⟨s,t⟩ := ih _ _ _ w
        exact ⟨fun _ g => List.mem_cons_of_mem a (s g),t⟩
    · obtain ⟨s,t⟩ := ih _ _ _ w
      exact ⟨fun _ g => List.mem_cons_of_mem a (s g),t⟩

theorem success (rel : X → X → Bool) (ok : List X → Bool) (eligible : X → Bool) (l : List X) (p : X → Bool)
    (w : ok (l.filter p)=true) (g : ∀ x, p x=true → eligible x=true)
    (k : ∀ x y, p x=true → p y=true → rel x y=true) : ∃ u, seek rel ok eligible l=some u := by
  induction l generalizing ok eligible with
  | nil => simp [seek] at *;exact w
  | cons a l ih =>
    rw [seek]
    cases h : p a
    · have d := ih ok eligible (by simpa [h] using w) g
      split
      · split
        · exact ⟨_,rfl⟩
        · exact d
      · exact d
    · rw [ite_eq_left (g _ h)]
      obtain ⟨v,r⟩ := ih (fun u => ok (a::u)) (fun x => eligible x && rel a x)
        (by simpa [h] using w) (fun x m => by simp [g x m,k a x h m])
      rw [r];exact ⟨_,rfl⟩
end OPAC.Pick
