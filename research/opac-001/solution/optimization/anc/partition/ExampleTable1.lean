import ExampleRow06
import ExampleRow07
import ExampleRow08
import ExampleRow09
import ExampleRow10
import ExampleRow11
namespace OPAC.Port.Audit
set_option maxRecDepth 20000
set_option maxHeartbeats 50000000
open OPAC.Pick
private theorem congrArg₂ {X Y Z : Type} (f : X → Y → Z) {a b : X} {x y : Y} (e : a=b) (g : x=y) : f a x=f b y := by rw [e,g]

def source1 : List Shape := [[8, 1], [5, 2, 1, 1], [4, 4, 1], [4, 3, 2], [3, 1, 1, 1, 1, 1, 1], [2, 2, 2, 1, 1, 1]]
def row1 : List (List Label) := [
    [([6, 1, 1, 1], 0), ([3, 2, 1, 1, 1, 1], 0), ([1, 1, 1, 1, 1, 1, 1, 1, 1], 2), ([5, 2, 2], 0), ([5, 2, 2], 1)],
    [([5, 3, 1], 3), ([3, 2, 1, 1, 1, 1], 3), ([5, 3, 1], 2), ([2, 2, 2, 2, 1], 3), ([3, 2, 1, 1, 1, 1], 1)],
    [([3, 2, 1, 1, 1, 1], 2), ([6, 1, 1, 1], 1), ([3, 2, 1, 1, 1, 1], 4), ([1, 1, 1, 1, 1, 1, 1, 1, 1], 1), ([2, 2, 2, 2, 1], 1)],
    [([5, 2, 2], 3), ([5, 2, 2], 2), ([2, 2, 2, 2, 1], 0), ([5, 2, 2], 4), ([5, 3, 1], 4)],
    [([6, 1, 1, 1], 2), ([1, 1, 1, 1, 1, 1, 1, 1, 1], 3), ([1, 1, 1, 1, 1, 1, 1, 1, 1], 0), ([6, 1, 1, 1], 4), ([1, 1, 1, 1, 1, 1, 1, 1, 1], 4)],
    [([2, 2, 2, 2, 1], 2), ([6, 1, 1, 1], 3), ([2, 2, 2, 2, 1], 4), ([5, 3, 1], 1), ([5, 3, 1], 0)]]

theorem table1 :
    source1.map (fun x => (List.range 5).map (fun i => at9 1 (x,i)))=row1 := by
  have aux (f : Label → Label) : source1.map (fun x => (List.range 5).map (fun i => f (x,i))) = [[f ([8, 1], 0),f ([8, 1], 1),f ([8, 1], 2),f ([8, 1], 3),f ([8, 1], 4)],[f ([5, 2, 1, 1], 0),f ([5, 2, 1, 1], 1),f ([5, 2, 1, 1], 2),f ([5, 2, 1, 1], 3),f ([5, 2, 1, 1], 4)],[f ([4, 4, 1], 0),f ([4, 4, 1], 1),f ([4, 4, 1], 2),f ([4, 4, 1], 3),f ([4, 4, 1], 4)],[f ([4, 3, 2], 0),f ([4, 3, 2], 1),f ([4, 3, 2], 2),f ([4, 3, 2], 3),f ([4, 3, 2], 4)],[f ([3, 1, 1, 1, 1, 1, 1], 0),f ([3, 1, 1, 1, 1, 1, 1], 1),f ([3, 1, 1, 1, 1, 1, 1], 2),f ([3, 1, 1, 1, 1, 1, 1], 3),f ([3, 1, 1, 1, 1, 1, 1], 4)],[f ([2, 2, 2, 1, 1, 1], 0),f ([2, 2, 2, 1, 1, 1], 1),f ([2, 2, 2, 1, 1, 1], 2),f ([2, 2, 2, 1, 1, 1], 3),f ([2, 2, 2, 1, 1, 1], 4)]] := rfl
  exact (aux (at9 1)).trans (congrArg₂ List.cons (congrArg₂ List.cons cell1_00 (congrArg₂ List.cons cell1_01 (congrArg₂ List.cons cell1_02 (congrArg₂ List.cons cell1_03 (congrArg₂ List.cons cell1_04 (rfl)))))) (congrArg₂ List.cons (congrArg₂ List.cons cell1_05 (congrArg₂ List.cons cell1_06 (congrArg₂ List.cons cell1_07 (congrArg₂ List.cons cell1_08 (congrArg₂ List.cons cell1_09 (rfl)))))) (congrArg₂ List.cons (congrArg₂ List.cons cell1_10 (congrArg₂ List.cons cell1_11 (congrArg₂ List.cons cell1_12 (congrArg₂ List.cons cell1_13 (congrArg₂ List.cons cell1_14 (rfl)))))) (congrArg₂ List.cons (congrArg₂ List.cons cell1_15 (congrArg₂ List.cons cell1_16 (congrArg₂ List.cons cell1_17 (congrArg₂ List.cons cell1_18 (congrArg₂ List.cons cell1_19 (rfl)))))) (congrArg₂ List.cons (congrArg₂ List.cons cell1_20 (congrArg₂ List.cons cell1_21 (congrArg₂ List.cons cell1_22 (congrArg₂ List.cons cell1_23 (congrArg₂ List.cons cell1_24 (rfl)))))) (congrArg₂ List.cons (congrArg₂ List.cons cell1_25 (congrArg₂ List.cons cell1_26 (congrArg₂ List.cons cell1_27 (congrArg₂ List.cons cell1_28 (congrArg₂ List.cons cell1_29 (rfl)))))) (rfl)))))))
#print axioms table1

def wires1 : List (Fiber false 9 1 × Fiber false 9 (1+1)) := [
  (⟨[8, 1],by decide⟩,⟨[6, 1, 1, 1],by decide⟩),
  (⟨[8, 1],by decide⟩,⟨[3, 2, 1, 1, 1, 1],by decide⟩),
  (⟨[8, 1],by decide⟩,⟨[1, 1, 1, 1, 1, 1, 1, 1, 1],by decide⟩),
  (⟨[8, 1],by decide⟩,⟨[5, 2, 2],by decide⟩),
  (⟨[8, 1],by decide⟩,⟨[5, 2, 2],by decide⟩),
  (⟨[5, 2, 1, 1],by decide⟩,⟨[5, 3, 1],by decide⟩),
  (⟨[5, 2, 1, 1],by decide⟩,⟨[3, 2, 1, 1, 1, 1],by decide⟩),
  (⟨[5, 2, 1, 1],by decide⟩,⟨[5, 3, 1],by decide⟩),
  (⟨[5, 2, 1, 1],by decide⟩,⟨[2, 2, 2, 2, 1],by decide⟩),
  (⟨[5, 2, 1, 1],by decide⟩,⟨[3, 2, 1, 1, 1, 1],by decide⟩),
  (⟨[4, 4, 1],by decide⟩,⟨[3, 2, 1, 1, 1, 1],by decide⟩),
  (⟨[4, 4, 1],by decide⟩,⟨[6, 1, 1, 1],by decide⟩),
  (⟨[4, 4, 1],by decide⟩,⟨[3, 2, 1, 1, 1, 1],by decide⟩),
  (⟨[4, 4, 1],by decide⟩,⟨[1, 1, 1, 1, 1, 1, 1, 1, 1],by decide⟩),
  (⟨[4, 4, 1],by decide⟩,⟨[2, 2, 2, 2, 1],by decide⟩),
  (⟨[4, 3, 2],by decide⟩,⟨[5, 2, 2],by decide⟩),
  (⟨[4, 3, 2],by decide⟩,⟨[5, 2, 2],by decide⟩),
  (⟨[4, 3, 2],by decide⟩,⟨[2, 2, 2, 2, 1],by decide⟩),
  (⟨[4, 3, 2],by decide⟩,⟨[5, 2, 2],by decide⟩),
  (⟨[4, 3, 2],by decide⟩,⟨[5, 3, 1],by decide⟩),
  (⟨[3, 1, 1, 1, 1, 1, 1],by decide⟩,⟨[6, 1, 1, 1],by decide⟩),
  (⟨[3, 1, 1, 1, 1, 1, 1],by decide⟩,⟨[1, 1, 1, 1, 1, 1, 1, 1, 1],by decide⟩),
  (⟨[3, 1, 1, 1, 1, 1, 1],by decide⟩,⟨[1, 1, 1, 1, 1, 1, 1, 1, 1],by decide⟩),
  (⟨[3, 1, 1, 1, 1, 1, 1],by decide⟩,⟨[6, 1, 1, 1],by decide⟩),
  (⟨[3, 1, 1, 1, 1, 1, 1],by decide⟩,⟨[1, 1, 1, 1, 1, 1, 1, 1, 1],by decide⟩),
  (⟨[2, 2, 2, 1, 1, 1],by decide⟩,⟨[2, 2, 2, 2, 1],by decide⟩),
  (⟨[2, 2, 2, 1, 1, 1],by decide⟩,⟨[6, 1, 1, 1],by decide⟩),
  (⟨[2, 2, 2, 1, 1, 1],by decide⟩,⟨[2, 2, 2, 2, 1],by decide⟩),
  (⟨[2, 2, 2, 1, 1, 1],by decide⟩,⟨[5, 3, 1],by decide⟩),
  (⟨[2, 2, 2, 1, 1, 1],by decide⟩,⟨[5, 3, 1],by decide⟩)]

def net1 := universal false 9 1 (by simp [good])
def view1 (u : Fiber false 9 1 × Fiber false 9 (1+1)) := (u.1.val,u.2.val)
theorem rules1 : graph net1 priority=sortBy priority wires1 := by
  have obs : (net1.nodes.map (fun x => (x.1,(net1.f x).1))).map view1=wires1.map view1 := by
    have aux (f : Label → Label) : net1.nodes.map (fun x => (x.1.val,(f (expose x)).1)) = [([8, 1],(f ([8, 1], 0)).1),([8, 1],(f ([8, 1], 1)).1),([8, 1],(f ([8, 1], 2)).1),([8, 1],(f ([8, 1], 3)).1),([8, 1],(f ([8, 1], 4)).1),([5, 2, 1, 1],(f ([5, 2, 1, 1], 0)).1),([5, 2, 1, 1],(f ([5, 2, 1, 1], 1)).1),([5, 2, 1, 1],(f ([5, 2, 1, 1], 2)).1),([5, 2, 1, 1],(f ([5, 2, 1, 1], 3)).1),([5, 2, 1, 1],(f ([5, 2, 1, 1], 4)).1),([4, 4, 1],(f ([4, 4, 1], 0)).1),([4, 4, 1],(f ([4, 4, 1], 1)).1),([4, 4, 1],(f ([4, 4, 1], 2)).1),([4, 4, 1],(f ([4, 4, 1], 3)).1),([4, 4, 1],(f ([4, 4, 1], 4)).1),([4, 3, 2],(f ([4, 3, 2], 0)).1),([4, 3, 2],(f ([4, 3, 2], 1)).1),([4, 3, 2],(f ([4, 3, 2], 2)).1),([4, 3, 2],(f ([4, 3, 2], 3)).1),([4, 3, 2],(f ([4, 3, 2], 4)).1),([3, 1, 1, 1, 1, 1, 1],(f ([3, 1, 1, 1, 1, 1, 1], 0)).1),([3, 1, 1, 1, 1, 1, 1],(f ([3, 1, 1, 1, 1, 1, 1], 1)).1),([3, 1, 1, 1, 1, 1, 1],(f ([3, 1, 1, 1, 1, 1, 1], 2)).1),([3, 1, 1, 1, 1, 1, 1],(f ([3, 1, 1, 1, 1, 1, 1], 3)).1),([3, 1, 1, 1, 1, 1, 1],(f ([3, 1, 1, 1, 1, 1, 1], 4)).1),([2, 2, 2, 1, 1, 1],(f ([2, 2, 2, 1, 1, 1], 0)).1),([2, 2, 2, 1, 1, 1],(f ([2, 2, 2, 1, 1, 1], 1)).1),([2, 2, 2, 1, 1, 1],(f ([2, 2, 2, 1, 1, 1], 2)).1),([2, 2, 2, 1, 1, 1],(f ([2, 2, 2, 1, 1, 1], 3)).1),([2, 2, 2, 1, 1, 1],(f ([2, 2, 2, 1, 1, 1], 4)).1)] := rfl
    rw [List.map_map]
    exact (aux (at9 1)).trans (congrArg₂ List.cons (congrArg (fun t : Label => (([8, 1] : Shape),t.1)) cell1_00) (congrArg₂ List.cons (congrArg (fun t : Label => (([8, 1] : Shape),t.1)) cell1_01) (congrArg₂ List.cons (congrArg (fun t : Label => (([8, 1] : Shape),t.1)) cell1_02) (congrArg₂ List.cons (congrArg (fun t : Label => (([8, 1] : Shape),t.1)) cell1_03) (congrArg₂ List.cons (congrArg (fun t : Label => (([8, 1] : Shape),t.1)) cell1_04) (congrArg₂ List.cons (congrArg (fun t : Label => (([5, 2, 1, 1] : Shape),t.1)) cell1_05) (congrArg₂ List.cons (congrArg (fun t : Label => (([5, 2, 1, 1] : Shape),t.1)) cell1_06) (congrArg₂ List.cons (congrArg (fun t : Label => (([5, 2, 1, 1] : Shape),t.1)) cell1_07) (congrArg₂ List.cons (congrArg (fun t : Label => (([5, 2, 1, 1] : Shape),t.1)) cell1_08) (congrArg₂ List.cons (congrArg (fun t : Label => (([5, 2, 1, 1] : Shape),t.1)) cell1_09) (congrArg₂ List.cons (congrArg (fun t : Label => (([4, 4, 1] : Shape),t.1)) cell1_10) (congrArg₂ List.cons (congrArg (fun t : Label => (([4, 4, 1] : Shape),t.1)) cell1_11) (congrArg₂ List.cons (congrArg (fun t : Label => (([4, 4, 1] : Shape),t.1)) cell1_12) (congrArg₂ List.cons (congrArg (fun t : Label => (([4, 4, 1] : Shape),t.1)) cell1_13) (congrArg₂ List.cons (congrArg (fun t : Label => (([4, 4, 1] : Shape),t.1)) cell1_14) (congrArg₂ List.cons (congrArg (fun t : Label => (([4, 3, 2] : Shape),t.1)) cell1_15) (congrArg₂ List.cons (congrArg (fun t : Label => (([4, 3, 2] : Shape),t.1)) cell1_16) (congrArg₂ List.cons (congrArg (fun t : Label => (([4, 3, 2] : Shape),t.1)) cell1_17) (congrArg₂ List.cons (congrArg (fun t : Label => (([4, 3, 2] : Shape),t.1)) cell1_18) (congrArg₂ List.cons (congrArg (fun t : Label => (([4, 3, 2] : Shape),t.1)) cell1_19) (congrArg₂ List.cons (congrArg (fun t : Label => (([3, 1, 1, 1, 1, 1, 1] : Shape),t.1)) cell1_20) (congrArg₂ List.cons (congrArg (fun t : Label => (([3, 1, 1, 1, 1, 1, 1] : Shape),t.1)) cell1_21) (congrArg₂ List.cons (congrArg (fun t : Label => (([3, 1, 1, 1, 1, 1, 1] : Shape),t.1)) cell1_22) (congrArg₂ List.cons (congrArg (fun t : Label => (([3, 1, 1, 1, 1, 1, 1] : Shape),t.1)) cell1_23) (congrArg₂ List.cons (congrArg (fun t : Label => (([3, 1, 1, 1, 1, 1, 1] : Shape),t.1)) cell1_24) (congrArg₂ List.cons (congrArg (fun t : Label => (([2, 2, 2, 1, 1, 1] : Shape),t.1)) cell1_25) (congrArg₂ List.cons (congrArg (fun t : Label => (([2, 2, 2, 1, 1, 1] : Shape),t.1)) cell1_26) (congrArg₂ List.cons (congrArg (fun t : Label => (([2, 2, 2, 1, 1, 1] : Shape),t.1)) cell1_27) (congrArg₂ List.cons (congrArg (fun t : Label => (([2, 2, 2, 1, 1, 1] : Shape),t.1)) cell1_28) (congrArg₂ List.cons (congrArg (fun t : Label => (([2, 2, 2, 1, 1, 1] : Shape),t.1)) cell1_29) (rfl)))))))))))))))))))))))))))))))
  have inj : ∀ x y, view1 x=view1 y → x=y := fun x y h =>
    Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  exact congrArg (sortBy priority) ((List.map_inj_right inj).mp obs)

theorem picked1 (x : Fiber false 9 1) :
    (x,(adj false 9 (by simp [good]) 1).go x) ∈ selected (sortBy priority wires1) := by
  rw [←rules1]
  exact (total net1 (zero false) priority).property x
#print axioms picked1
end OPAC.Port.Audit
