import CoreRimCriterion
import CoreMeaning
namespace OPAC.Core.Rim
open List

/-- Read out the cells of the skew diagram from the top row down,
within each row from right to left. -/
def cells (r : Nat) : Shape → Shape → List (Nat × Nat)
| a::x,b::y => ((List.range (a-b)).map (fun i : Nat => (r,a-1-i))) ++ cells (r+1) x y
| _,_ => []

def diagonal (p : Nat × Nat) := (p.2:Int)-p.1
def stripe (c : Int) (n : Nat) := (List.range n).map (fun i : Nat => c-(i:Int))

theorem stripe_add (c : Int) (m n : Nat) :
    stripe c (m+n)=stripe c m++stripe (c-m) n := by
  induction n with
  | zero => simp [stripe]
  | succ n ih =>
    simp only [stripe,Nat.add_succ,List.range_succ,List.map_append,List.map_cons,
      List.map_nil] at ih ⊢
    rw [ih,List.append_assoc]
    simp;omega

theorem no_cells (r : Nat) (l : Shape) : cells r l l=[] := by
  induction l generalizing r <;> simp_all [cells]

theorem row (r a b : Nat) :
    ((List.range (a-b)).map (fun i : Nat => (r,a-1-i))).map diagonal=stripe (a-1-(r:Int)) (a-b) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro i m
  have := List.mem_range.mp m
  simp only [Function.comp_apply,diagonal]
  omega

theorem top_cells {a n : Nat} {l y : Shape} (h : Top n (a::l) y) (r : Nat) :
    (cells r (a::l) y).map diagonal=stripe (a-1-(r:Int)) n := by
  generalize e : a::l=x at h
  induction h generalizing a l r with
  | single p =>
    cases e
    rw [cells,no_cells,List.append_nil,row]
  | @next i j k t s p h ih =>
    cases e
    rw [cells,List.map_append,row,ih _ rfl,stripe_add]
    congr 2
    omega

theorem consecutive {x y : Shape} {n : Nat} (h : Strip n x y) (r : Nat) :
    ∃ c, (cells r x y).map diagonal=stripe c n := by
  induction h generalizing r with
  | @start l s h =>
    cases l with
    | nil => cases h
    | cons a l => exact ⟨_,top_cells h r⟩
  | @skip a l s h ih =>
    obtain ⟨c,e⟩ := ih (r+1)
    exact ⟨c,by simp [cells,e]⟩

theorem alternating {x y : Shape} {n : Nat} (h : Strip n x y) (r : Nat) :
    ∃ c, (cells r x y).map (fun p => color p.1 p.2)=
      (List.range n).map (fun i : Nat => if (c-(i:Int))%2=0 then (1:Int) else -1) := by
  obtain ⟨c,e⟩ := consecutive h r
  let shade := fun t : Int => if t%2=0 then (1:Int) else -1
  have t := congrArg (List.map shade) e
  rw [List.map_map,stripe,List.map_map] at t
  refine ⟨c,Eq.trans ?_ t⟩
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_apply,color,shade,diagonal]
  have a : (p.1+p.2)%2=0 ↔ ((p.2:Int)-p.1)%2=0 := by omega
  simp only [a];rfl

#print axioms consecutive
#print axioms alternating
end OPAC.Core.Rim
