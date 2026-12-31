import Cross
namespace OPAC.Port
open Cell (valid energy color index)
open Network (bits everyBit)
open Lattice (T)
set_option maxHeartbeats 1500000
def bit (e : Bool) : Int := if e then 1 else 0
theorem finiteCells (N : Int) :
    Small (fun x => (∃ k, (k=1 ∨ k=2 ∨ k=3) ∧ valid k x) ∧ energy x=N) := by
  let r := 100+20*N.natAbs
  refine ⟨Cell.allCells r,?_⟩
  rintro (⟨i,m,d,x⟩|⟨t,a,b,d⟩) ⟨⟨k,u,v⟩,e⟩
  · obtain ⟨_,w,z⟩ := v
    change (width x:Int)-x.length+k*m≤i ∧ i<(width x:Int)-x.length+k*(1-m) at z
    have h := cutSpec (xs:=x) w
    have j := widthSum x
    have l := triangleBounds m
    simp only [energy] at e
    have b : -(r:Int)≤i ∧ i≤r := by rcases u with rfl|rfl|rfl <;> omega
    exact List.mem_append.mpr (.inl (List.mem_flatMap.mpr
      ⟨i,boxSpec b.1 b.2,List.mem_flatMap.mpr ⟨m,boxSpec (by omega) (by omega),List.mem_flatMap.mpr
        ⟨d,everyBit _,List.mem_map.mpr ⟨x,shapesSpec w (by omega),rfl⟩⟩⟩⟩))
  · have g : (a.natAbs:Int)+b.natAbs≤N := by
      rw [←e];simp only [energy,Tiles.height]; split
      · exact (latticeBounds _ _).1
      · rename_i h;exact (latticeBounds _ _).2 (v.1.2.resolve_left h)
    exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨t,Network.everyTag _,List.mem_flatMap.mpr
      ⟨a,boxSpec (by omega) (by omega),List.mem_flatMap.mpr ⟨b,boxSpec (by omega) (by omega),
        List.mem_map.mpr ⟨d,everyBit _,rfl⟩⟩⟩⟩))

def edgeI (k m r : Int) (e : Bool) := if e then r+k*(1-m)-1 else r+k*m
abbrev Base := Int × Shape
def base (N : Int) (b : Base) := b.1≤0 ∧ IsPart b.2 ∧ T b.1+2*b.2.sum=N
theorem smallBase (N : Int) : Small (base N) := by
  let r := N.natAbs+1
  refine ⟨(box r).flatMap fun m => (shapes r).map (Prod.mk m),?_⟩
  rintro ⟨m,x⟩ ⟨_,v,g⟩
  change T m+2*x.sum=N at g
  have := triangleBounds m
  exact List.mem_flatMap.mpr ⟨m,boxSpec (by omega) (by omega),List.mem_map.mpr
    ⟨x,shapesSpec v (by omega),rfl⟩⟩

set_option synthInstance.maxSize 512
instance (N : Int) (b : Base) : Decidable (base N b) := by unfold base;infer_instance
end OPAC.Port
