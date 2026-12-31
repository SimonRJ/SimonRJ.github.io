import ExampleRow00
import ExampleRow01
import ExampleRow02
import ExampleRow03
import ExampleRow04
import ExampleRow05
namespace OPAC.Port.Audit
set_option maxRecDepth 20000
set_option maxHeartbeats 50000000
open OPAC.Pick
private theorem congrArg₂ {X Y Z : Type} (f : X → Y → Z) {a b : X} {x y : Y} (e : a=b) (g : x=y) : f a x=f b y := by rw [e,g]

def source0 : List Shape := [[7, 2], [5, 1, 1, 1, 1], [4, 3, 1, 1], [4, 2, 2, 1], [3, 3, 3], [2, 2, 1, 1, 1, 1, 1]]
def row0 : List (List Label) := [
    [([8, 1], 2), ([5, 2, 1, 1], 3), ([8, 1], 0), ([4, 3, 2], 2), ([5, 2, 1, 1], 1)],
    [([2, 2, 2, 1, 1, 1], 0), ([3, 1, 1, 1, 1, 1, 1], 3), ([5, 2, 1, 1], 0), ([8, 1], 4), ([5, 2, 1, 1], 2)],
    [([4, 3, 2], 1), ([4, 4, 1], 2), ([4, 3, 2], 0), ([4, 4, 1], 4), ([4, 4, 1], 1)],
    [([3, 1, 1, 1, 1, 1, 1], 1), ([2, 2, 2, 1, 1, 1], 3), ([2, 2, 2, 1, 1, 1], 1), ([2, 2, 2, 1, 1, 1], 2), ([2, 2, 2, 1, 1, 1], 4)],
    [([4, 3, 2], 3), ([8, 1], 3), ([4, 4, 1], 0), ([5, 2, 1, 1], 4), ([4, 3, 2], 4)],
    [([3, 1, 1, 1, 1, 1, 1], 2), ([4, 4, 1], 3), ([3, 1, 1, 1, 1, 1, 1], 4), ([8, 1], 1), ([3, 1, 1, 1, 1, 1, 1], 0)]]

theorem table0 :
    source0.map (fun x => (List.range 5).map (fun i => at9 0 (x,i)))=row0 := by
  have aux (f : Label → Label) : source0.map (fun x => (List.range 5).map (fun i => f (x,i))) = [[f ([7, 2], 0),f ([7, 2], 1),f ([7, 2], 2),f ([7, 2], 3),f ([7, 2], 4)],[f ([5, 1, 1, 1, 1], 0),f ([5, 1, 1, 1, 1], 1),f ([5, 1, 1, 1, 1], 2),f ([5, 1, 1, 1, 1], 3),f ([5, 1, 1, 1, 1], 4)],[f ([4, 3, 1, 1], 0),f ([4, 3, 1, 1], 1),f ([4, 3, 1, 1], 2),f ([4, 3, 1, 1], 3),f ([4, 3, 1, 1], 4)],[f ([4, 2, 2, 1], 0),f ([4, 2, 2, 1], 1),f ([4, 2, 2, 1], 2),f ([4, 2, 2, 1], 3),f ([4, 2, 2, 1], 4)],[f ([3, 3, 3], 0),f ([3, 3, 3], 1),f ([3, 3, 3], 2),f ([3, 3, 3], 3),f ([3, 3, 3], 4)],[f ([2, 2, 1, 1, 1, 1, 1], 0),f ([2, 2, 1, 1, 1, 1, 1], 1),f ([2, 2, 1, 1, 1, 1, 1], 2),f ([2, 2, 1, 1, 1, 1, 1], 3),f ([2, 2, 1, 1, 1, 1, 1], 4)]] := rfl
  exact (aux (at9 0)).trans (congrArg₂ List.cons (congrArg₂ List.cons cell0_00 (congrArg₂ List.cons cell0_01 (congrArg₂ List.cons cell0_02 (congrArg₂ List.cons cell0_03 (congrArg₂ List.cons cell0_04 (rfl)))))) (congrArg₂ List.cons (congrArg₂ List.cons cell0_05 (congrArg₂ List.cons cell0_06 (congrArg₂ List.cons cell0_07 (congrArg₂ List.cons cell0_08 (congrArg₂ List.cons cell0_09 (rfl)))))) (congrArg₂ List.cons (congrArg₂ List.cons cell0_10 (congrArg₂ List.cons cell0_11 (congrArg₂ List.cons cell0_12 (congrArg₂ List.cons cell0_13 (congrArg₂ List.cons cell0_14 (rfl)))))) (congrArg₂ List.cons (congrArg₂ List.cons cell0_15 (congrArg₂ List.cons cell0_16 (congrArg₂ List.cons cell0_17 (congrArg₂ List.cons cell0_18 (congrArg₂ List.cons cell0_19 (rfl)))))) (congrArg₂ List.cons (congrArg₂ List.cons cell0_20 (congrArg₂ List.cons cell0_21 (congrArg₂ List.cons cell0_22 (congrArg₂ List.cons cell0_23 (congrArg₂ List.cons cell0_24 (rfl)))))) (congrArg₂ List.cons (congrArg₂ List.cons cell0_25 (congrArg₂ List.cons cell0_26 (congrArg₂ List.cons cell0_27 (congrArg₂ List.cons cell0_28 (congrArg₂ List.cons cell0_29 (rfl)))))) (rfl)))))))
#print axioms table0

def wires0 : List (Fiber false 9 0 × Fiber false 9 (0+1)) := [
  (⟨[7, 2],by decide⟩,⟨[8, 1],by decide⟩),
  (⟨[7, 2],by decide⟩,⟨[5, 2, 1, 1],by decide⟩),
  (⟨[7, 2],by decide⟩,⟨[8, 1],by decide⟩),
  (⟨[7, 2],by decide⟩,⟨[4, 3, 2],by decide⟩),
  (⟨[7, 2],by decide⟩,⟨[5, 2, 1, 1],by decide⟩),
  (⟨[5, 1, 1, 1, 1],by decide⟩,⟨[2, 2, 2, 1, 1, 1],by decide⟩),
  (⟨[5, 1, 1, 1, 1],by decide⟩,⟨[3, 1, 1, 1, 1, 1, 1],by decide⟩),
  (⟨[5, 1, 1, 1, 1],by decide⟩,⟨[5, 2, 1, 1],by decide⟩),
  (⟨[5, 1, 1, 1, 1],by decide⟩,⟨[8, 1],by decide⟩),
  (⟨[5, 1, 1, 1, 1],by decide⟩,⟨[5, 2, 1, 1],by decide⟩),
  (⟨[4, 3, 1, 1],by decide⟩,⟨[4, 3, 2],by decide⟩),
  (⟨[4, 3, 1, 1],by decide⟩,⟨[4, 4, 1],by decide⟩),
  (⟨[4, 3, 1, 1],by decide⟩,⟨[4, 3, 2],by decide⟩),
  (⟨[4, 3, 1, 1],by decide⟩,⟨[4, 4, 1],by decide⟩),
  (⟨[4, 3, 1, 1],by decide⟩,⟨[4, 4, 1],by decide⟩),
  (⟨[4, 2, 2, 1],by decide⟩,⟨[3, 1, 1, 1, 1, 1, 1],by decide⟩),
  (⟨[4, 2, 2, 1],by decide⟩,⟨[2, 2, 2, 1, 1, 1],by decide⟩),
  (⟨[4, 2, 2, 1],by decide⟩,⟨[2, 2, 2, 1, 1, 1],by decide⟩),
  (⟨[4, 2, 2, 1],by decide⟩,⟨[2, 2, 2, 1, 1, 1],by decide⟩),
  (⟨[4, 2, 2, 1],by decide⟩,⟨[2, 2, 2, 1, 1, 1],by decide⟩),
  (⟨[3, 3, 3],by decide⟩,⟨[4, 3, 2],by decide⟩),
  (⟨[3, 3, 3],by decide⟩,⟨[8, 1],by decide⟩),
  (⟨[3, 3, 3],by decide⟩,⟨[4, 4, 1],by decide⟩),
  (⟨[3, 3, 3],by decide⟩,⟨[5, 2, 1, 1],by decide⟩),
  (⟨[3, 3, 3],by decide⟩,⟨[4, 3, 2],by decide⟩),
  (⟨[2, 2, 1, 1, 1, 1, 1],by decide⟩,⟨[3, 1, 1, 1, 1, 1, 1],by decide⟩),
  (⟨[2, 2, 1, 1, 1, 1, 1],by decide⟩,⟨[4, 4, 1],by decide⟩),
  (⟨[2, 2, 1, 1, 1, 1, 1],by decide⟩,⟨[3, 1, 1, 1, 1, 1, 1],by decide⟩),
  (⟨[2, 2, 1, 1, 1, 1, 1],by decide⟩,⟨[8, 1],by decide⟩),
  (⟨[2, 2, 1, 1, 1, 1, 1],by decide⟩,⟨[3, 1, 1, 1, 1, 1, 1],by decide⟩)]

def net0 := universal false 9 0 (by simp [good])
def view0 (u : Fiber false 9 0 × Fiber false 9 (0+1)) := (u.1.val,u.2.val)
theorem rules0 : graph net0 priority=sortBy priority wires0 := by
  have obs : (net0.nodes.map (fun x => (x.1,(net0.f x).1))).map view0=wires0.map view0 := by
    have aux (f : Label → Label) : net0.nodes.map (fun x => (x.1.val,(f (expose x)).1)) = [([7, 2],(f ([7, 2], 0)).1),([7, 2],(f ([7, 2], 1)).1),([7, 2],(f ([7, 2], 2)).1),([7, 2],(f ([7, 2], 3)).1),([7, 2],(f ([7, 2], 4)).1),([5, 1, 1, 1, 1],(f ([5, 1, 1, 1, 1], 0)).1),([5, 1, 1, 1, 1],(f ([5, 1, 1, 1, 1], 1)).1),([5, 1, 1, 1, 1],(f ([5, 1, 1, 1, 1], 2)).1),([5, 1, 1, 1, 1],(f ([5, 1, 1, 1, 1], 3)).1),([5, 1, 1, 1, 1],(f ([5, 1, 1, 1, 1], 4)).1),([4, 3, 1, 1],(f ([4, 3, 1, 1], 0)).1),([4, 3, 1, 1],(f ([4, 3, 1, 1], 1)).1),([4, 3, 1, 1],(f ([4, 3, 1, 1], 2)).1),([4, 3, 1, 1],(f ([4, 3, 1, 1], 3)).1),([4, 3, 1, 1],(f ([4, 3, 1, 1], 4)).1),([4, 2, 2, 1],(f ([4, 2, 2, 1], 0)).1),([4, 2, 2, 1],(f ([4, 2, 2, 1], 1)).1),([4, 2, 2, 1],(f ([4, 2, 2, 1], 2)).1),([4, 2, 2, 1],(f ([4, 2, 2, 1], 3)).1),([4, 2, 2, 1],(f ([4, 2, 2, 1], 4)).1),([3, 3, 3],(f ([3, 3, 3], 0)).1),([3, 3, 3],(f ([3, 3, 3], 1)).1),([3, 3, 3],(f ([3, 3, 3], 2)).1),([3, 3, 3],(f ([3, 3, 3], 3)).1),([3, 3, 3],(f ([3, 3, 3], 4)).1),([2, 2, 1, 1, 1, 1, 1],(f ([2, 2, 1, 1, 1, 1, 1], 0)).1),([2, 2, 1, 1, 1, 1, 1],(f ([2, 2, 1, 1, 1, 1, 1], 1)).1),([2, 2, 1, 1, 1, 1, 1],(f ([2, 2, 1, 1, 1, 1, 1], 2)).1),([2, 2, 1, 1, 1, 1, 1],(f ([2, 2, 1, 1, 1, 1, 1], 3)).1),([2, 2, 1, 1, 1, 1, 1],(f ([2, 2, 1, 1, 1, 1, 1], 4)).1)] := rfl
    rw [List.map_map]
    exact (aux (at9 0)).trans (congrArg₂ List.cons (congrArg (fun t : Label => (([7, 2] : Shape),t.1)) cell0_00) (congrArg₂ List.cons (congrArg (fun t : Label => (([7, 2] : Shape),t.1)) cell0_01) (congrArg₂ List.cons (congrArg (fun t : Label => (([7, 2] : Shape),t.1)) cell0_02) (congrArg₂ List.cons (congrArg (fun t : Label => (([7, 2] : Shape),t.1)) cell0_03) (congrArg₂ List.cons (congrArg (fun t : Label => (([7, 2] : Shape),t.1)) cell0_04) (congrArg₂ List.cons (congrArg (fun t : Label => (([5, 1, 1, 1, 1] : Shape),t.1)) cell0_05) (congrArg₂ List.cons (congrArg (fun t : Label => (([5, 1, 1, 1, 1] : Shape),t.1)) cell0_06) (congrArg₂ List.cons (congrArg (fun t : Label => (([5, 1, 1, 1, 1] : Shape),t.1)) cell0_07) (congrArg₂ List.cons (congrArg (fun t : Label => (([5, 1, 1, 1, 1] : Shape),t.1)) cell0_08) (congrArg₂ List.cons (congrArg (fun t : Label => (([5, 1, 1, 1, 1] : Shape),t.1)) cell0_09) (congrArg₂ List.cons (congrArg (fun t : Label => (([4, 3, 1, 1] : Shape),t.1)) cell0_10) (congrArg₂ List.cons (congrArg (fun t : Label => (([4, 3, 1, 1] : Shape),t.1)) cell0_11) (congrArg₂ List.cons (congrArg (fun t : Label => (([4, 3, 1, 1] : Shape),t.1)) cell0_12) (congrArg₂ List.cons (congrArg (fun t : Label => (([4, 3, 1, 1] : Shape),t.1)) cell0_13) (congrArg₂ List.cons (congrArg (fun t : Label => (([4, 3, 1, 1] : Shape),t.1)) cell0_14) (congrArg₂ List.cons (congrArg (fun t : Label => (([4, 2, 2, 1] : Shape),t.1)) cell0_15) (congrArg₂ List.cons (congrArg (fun t : Label => (([4, 2, 2, 1] : Shape),t.1)) cell0_16) (congrArg₂ List.cons (congrArg (fun t : Label => (([4, 2, 2, 1] : Shape),t.1)) cell0_17) (congrArg₂ List.cons (congrArg (fun t : Label => (([4, 2, 2, 1] : Shape),t.1)) cell0_18) (congrArg₂ List.cons (congrArg (fun t : Label => (([4, 2, 2, 1] : Shape),t.1)) cell0_19) (congrArg₂ List.cons (congrArg (fun t : Label => (([3, 3, 3] : Shape),t.1)) cell0_20) (congrArg₂ List.cons (congrArg (fun t : Label => (([3, 3, 3] : Shape),t.1)) cell0_21) (congrArg₂ List.cons (congrArg (fun t : Label => (([3, 3, 3] : Shape),t.1)) cell0_22) (congrArg₂ List.cons (congrArg (fun t : Label => (([3, 3, 3] : Shape),t.1)) cell0_23) (congrArg₂ List.cons (congrArg (fun t : Label => (([3, 3, 3] : Shape),t.1)) cell0_24) (congrArg₂ List.cons (congrArg (fun t : Label => (([2, 2, 1, 1, 1, 1, 1] : Shape),t.1)) cell0_25) (congrArg₂ List.cons (congrArg (fun t : Label => (([2, 2, 1, 1, 1, 1, 1] : Shape),t.1)) cell0_26) (congrArg₂ List.cons (congrArg (fun t : Label => (([2, 2, 1, 1, 1, 1, 1] : Shape),t.1)) cell0_27) (congrArg₂ List.cons (congrArg (fun t : Label => (([2, 2, 1, 1, 1, 1, 1] : Shape),t.1)) cell0_28) (congrArg₂ List.cons (congrArg (fun t : Label => (([2, 2, 1, 1, 1, 1, 1] : Shape),t.1)) cell0_29) (rfl)))))))))))))))))))))))))))))))
  have inj : ∀ x y, view0 x=view0 y → x=y := fun x y h =>
    Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  exact congrArg (sortBy priority) ((List.map_inj_right inj).mp obs)

theorem picked0 (x : Fiber false 9 0) :
    (x,(adj false 9 (by simp [good]) 0).go x) ∈ selected (sortBy priority wires0) := by
  rw [←rules0]
  exact (total net0 (zero false) priority).property x
#print axioms picked0
end OPAC.Port.Audit
