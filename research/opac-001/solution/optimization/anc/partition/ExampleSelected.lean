import ExampleTable0
import ExampleTable1
import ExampleMatchings
import CycleSeven
namespace OPAC.Port.Audit
open OPAC.Pick OPAC.Modified
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
def cols : List Shape := [[8,1],[5,2,1,1],[4,3,2],[4,4,1],[2,2,2,1,1,1],[3,1,1,1,1,1,1]]
def freq (ys : List Label) := cols.map fun b => (ys.filter (fun y => y.1==b)).length
theorem matrixEquation :
    (source0.map fun x => freq ((List.range 5).map (fun i => at9 0 (x,i))))=matrix := by
  have h := congrArg (List.map freq) table0
  rw [List.map_map] at h
  exact h.trans (show List.map freq row0=matrix by decide +kernel)
theorem firstRow : (List.range 5).map (fun i => at9 0 ([7,2],i))=
    [([8,1],2),([5,2,1,1],3),([8,1],0),([4,3,2],2),([5,2,1,1],1)] :=
  congrArg (fun l : List (List Label) => l.headD []) table0

open Std
theorem sortedCheck {X : Type} [DecidableEq X] (key : X → List Int)
    (inj : ∀ x y, key x=key y → x=y) (l r : List X)
    (h : l ⊆ r ∧ r ⊆ l) (nd : r.Nodup)
    (q : r.Pairwise (fun x y => (compare (key x) (key y)).isLE=true)) :
    sortBy key l=r := by
  let le := fun x y => (compare (key x) (key y)).isLE
  have pw := List.pairwise_mergeSort (le:=le) (fun _ _ _ => TransOrd.isLE_trans)
    (by intro x y;unfold le;rw [OrientedOrd.eq_swap (a:=key x) (b:=key y)]
        cases compare (key y) (key x) <;> rfl)
  apply List.Perm.eq_of_pairwise _ (pw _) q
  · apply (List.mergeSort_perm _ _).trans
    exact (List.perm_ext_iff_of_nodup (noRepeat _) nd).mpr (fun x =>
      (memUnique x l).trans ⟨fun v => h.1 v,fun v => h.2 v⟩)
  · intro x y _ _ a b
    apply inj;apply LawfulEqOrd.compare_eq_iff_eq.mp
    change (compare (key x) (key y)).isLE=true at a
    unfold le at b
    rw [OrientedOrd.eq_swap (a:=key y) (b:=key x)] at b
    cases e : compare (key x) (key y) <;> simp [e] at *

def sorted0 : List (Fiber false 9 0 × Fiber false 9 (0+1)) := [
  (⟨[4, 3, 1, 1],by decide⟩,⟨[4, 3, 2],by decide⟩),
  (⟨[4, 3, 1, 1],by decide⟩,⟨[4, 4, 1],by decide⟩),
  (⟨[5, 1, 1, 1, 1],by decide⟩,⟨[5, 2, 1, 1],by decide⟩),
  (⟨[7, 2],by decide⟩,⟨[8, 1],by decide⟩),
  (⟨[2, 2, 1, 1, 1, 1, 1],by decide⟩,⟨[3, 1, 1, 1, 1, 1, 1],by decide⟩),
  (⟨[3, 3, 3],by decide⟩,⟨[4, 3, 2],by decide⟩),
  (⟨[5, 1, 1, 1, 1],by decide⟩,⟨[3, 1, 1, 1, 1, 1, 1],by decide⟩),
  (⟨[4, 2, 2, 1],by decide⟩,⟨[2, 2, 2, 1, 1, 1],by decide⟩),
  (⟨[7, 2],by decide⟩,⟨[5, 2, 1, 1],by decide⟩),
  (⟨[3, 3, 3],by decide⟩,⟨[4, 4, 1],by decide⟩),
  (⟨[5, 1, 1, 1, 1],by decide⟩,⟨[2, 2, 2, 1, 1, 1],by decide⟩),
  (⟨[7, 2],by decide⟩,⟨[4, 3, 2],by decide⟩),
  (⟨[4, 2, 2, 1],by decide⟩,⟨[3, 1, 1, 1, 1, 1, 1],by decide⟩),
  (⟨[3, 3, 3],by decide⟩,⟨[5, 2, 1, 1],by decide⟩),
  (⟨[5, 1, 1, 1, 1],by decide⟩,⟨[8, 1],by decide⟩),
  (⟨[2, 2, 1, 1, 1, 1, 1],by decide⟩,⟨[4, 4, 1],by decide⟩),
  (⟨[3, 3, 3],by decide⟩,⟨[8, 1],by decide⟩),
  (⟨[2, 2, 1, 1, 1, 1, 1],by decide⟩,⟨[8, 1],by decide⟩)]
theorem ordered0 : sortBy priority wires0=sorted0 := by
  apply sortedCheck _ priorityInj <;> decide +kernel
def sorted1 : List (Fiber false 9 1 × Fiber false 9 (1+1)) := [
  (⟨[2, 2, 2, 1, 1, 1],by decide⟩,⟨[2, 2, 2, 2, 1],by decide⟩),
  (⟨[5, 2, 1, 1],by decide⟩,⟨[5, 3, 1],by decide⟩),
  (⟨[4, 3, 2],by decide⟩,⟨[5, 2, 2],by decide⟩),
  (⟨[4, 3, 2],by decide⟩,⟨[5, 3, 1],by decide⟩),
  (⟨[3, 1, 1, 1, 1, 1, 1],by decide⟩,⟨[1, 1, 1, 1, 1, 1, 1, 1, 1],by decide⟩),
  (⟨[5, 2, 1, 1],by decide⟩,⟨[3, 2, 1, 1, 1, 1],by decide⟩),
  (⟨[8, 1],by decide⟩,⟨[6, 1, 1, 1],by decide⟩),
  (⟨[5, 2, 1, 1],by decide⟩,⟨[2, 2, 2, 2, 1],by decide⟩),
  (⟨[8, 1],by decide⟩,⟨[5, 2, 2],by decide⟩),
  (⟨[4, 3, 2],by decide⟩,⟨[2, 2, 2, 2, 1],by decide⟩),
  (⟨[4, 4, 1],by decide⟩,⟨[3, 2, 1, 1, 1, 1],by decide⟩),
  (⟨[4, 4, 1],by decide⟩,⟨[6, 1, 1, 1],by decide⟩),
  (⟨[3, 1, 1, 1, 1, 1, 1],by decide⟩,⟨[6, 1, 1, 1],by decide⟩),
  (⟨[4, 4, 1],by decide⟩,⟨[2, 2, 2, 2, 1],by decide⟩),
  (⟨[2, 2, 2, 1, 1, 1],by decide⟩,⟨[5, 3, 1],by decide⟩),
  (⟨[2, 2, 2, 1, 1, 1],by decide⟩,⟨[6, 1, 1, 1],by decide⟩),
  (⟨[8, 1],by decide⟩,⟨[3, 2, 1, 1, 1, 1],by decide⟩),
  (⟨[4, 4, 1],by decide⟩,⟨[1, 1, 1, 1, 1, 1, 1, 1, 1],by decide⟩),
  (⟨[8, 1],by decide⟩,⟨[1, 1, 1, 1, 1, 1, 1, 1, 1],by decide⟩)]
theorem ordered1 : sortBy priority wires1=sorted1 := by
  apply sortedCheck _ priorityInj <;> decide +kernel
def bold : List (Shape × Shape) :=
  [([4,3,1,1],[4,3,2]), ([5,1,1,1,1],[5,2,1,1]), ([7,2],[8,1]),
   ([2,2,1,1,1,1,1],[3,1,1,1,1,1,1]), ([4,2,2,1],[2,2,2,1,1,1]), ([3,3,3],[4,4,1])]
theorem boldEq : (selected (sortBy priority wires0)).map view0=bold := by
  rw [ordered0];decide +kernel
def nextLayer : List (Shape × Shape) :=
  [([2,2,2,1,1,1],[2,2,2,2,1]), ([5,2,1,1],[5,3,1]), ([4,3,2],[5,2,2]),
   ([3,1,1,1,1,1,1],[1,1,1,1,1,1,1,1,1]), ([8,1],[6,1,1,1]), ([4,4,1],[3,2,1,1,1,1])]
theorem nextEq : (selected (sortBy priority wires1)).map view1=nextLayer := by
  rw [ordered1];decide +kernel
def choiceAt (l : List (Shape × Shape)) (x : Shape) := ((l.find? fun p => p.1==x).getD ([],[])).2
def choices : List Shape := [[8,1],[5,2,1,1],[4,3,2],[2,2,2,1,1,1],[4,4,1],[3,1,1,1,1,1,1]]
theorem firstStep (x : Fiber false 9 0) :
    ((adj false 9 (by simp [good]) 0).go x).val=choiceAt bold x.val := by
  have localStep (u : Fiber false 9 0) (v : Fiber false 9 (0+1))
      (hit : (u,v) ∈ selected (sortBy priority wires0)) :
      v.val=choiceAt bold u.val := by
    have z := List.mem_map_of_mem (f:=view0) hit
    rw [boldEq] at z
    have t : ∀ p ∈ bold, p.2=choiceAt bold p.1 := by decide +kernel
    exact t (view0 (u,v)) z
  exact localStep x _ (picked0 x)
theorem secondStep (x : Fiber false 9 1) :
    ((adj false 9 (by simp [good]) 1).go x).val=choiceAt nextLayer x.val := by
  have localStep (u : Fiber false 9 1) (v : Fiber false 9 (1+1))
      (hit : (u,v) ∈ selected (sortBy priority wires1)) :
      v.val=choiceAt nextLayer u.val := by
    have z := List.mem_map_of_mem (f:=view1) hit
    rw [nextEq] at z
    have t : ∀ p ∈ nextLayer, p.2=choiceAt nextLayer p.1 := by decide +kernel
    exact t (view1 (u,v)) z
  exact localStep x _ (picked1 x)
theorem selectedColumns : source0.map (choiceAt bold)=choices := by decide +kernel

end OPAC.Port.Audit
