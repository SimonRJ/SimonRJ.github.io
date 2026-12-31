import Unlabel

namespace OPAC.Port
def cells (x : Shape) (i : Nat) := x[i]?.getD 0
def commonCells (x y : Shape) (rows : List Nat) :=
  (rows.map fun i => min (cells x i) (cells y i)).sum
def outside (x y : Shape) (rows : List Nat) :=
  (rows.map fun i => cells x i - cells y i).sum

theorem cellSum (x : Shape) (n : Nat) (l : x.length≤n) :
    ((List.range n).map (cells x)).sum=x.sum := by
  induction n generalizing x with
  | zero =>
    have : x=[] := by cases x <;> simp_all
    simp [this]
  | succ n ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map]
    have e : cells x ∘ Nat.succ=cells x.tail := by funext i;cases x <;> rfl
    rw [e,ih _ (by simp;omega)]
    cases x <;> rfl

theorem splitArea (x y : Shape) (rows : List Nat) :
    commonCells x y rows + outside x y rows=(rows.map (cells x)).sum := by
  induction rows with
  | nil => rfl
  | cons i l ih =>
    unfold commonCells outside at *
    simp only [List.map_cons,List.sum_cons]
    omega

theorem bothAreas (x y : Shape) (rows : List Nat) :
    ((rows.map fun i => Words.cellRow y i - Words.cellRow x i).map Int.natAbs).sum =
    outside x y rows + outside y x rows := by
  induction rows with
  | nil => rfl
  | cons i l ih =>
    unfold outside at *
    simp only [List.map_cons,List.sum_cons]
    have e (z : Shape) : Words.cellRow z i=(cells z i:Int) := rfl
    rw [e y,e x];omega

theorem geometricPriority {s : Bool} {n : Nat} {r : Int} (x : Fiber s n r) (y : Fiber s n (r+1)) :
    let l := List.range n
    let c := commonCells x.val y.val l
    outside x.val y.val l=n-c ∧ outside y.val x.val l=n-c ∧
    (priority (x,y)).head?=some ((2*(n-c):Nat):Int) := by
  have g {i : Int} (z : Fiber s n i) : ((List.range n).map (cells z.val)).sum=n := by
    have := cutSpec z.property.1
    rw [cellSum _ _ (by have := z.property.2.1;omega),z.property.2.1]
  have a := splitArea x.val y.val (List.range n)
  have b := splitArea y.val x.val (List.range n)
  have e : commonCells y.val x.val (List.range n)=commonCells x.val y.val (List.range n) := by
    unfold commonCells;simp [Nat.min_comm]
  rw [g x] at a
  rw [e,g y] at b
  simp only [priority,List.head?_cons,Option.some.injEq,changes,bothAreas]
  omega
#print axioms geometricPriority
end OPAC.Port
