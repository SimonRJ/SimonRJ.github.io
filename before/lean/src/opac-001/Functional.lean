import Decs
import Network
import Cover
namespace OPAC.Network
open Tiles (Tag Tile)
open Node
open Lattice (T shift)
open Tiles.Tag
def tags := [q,hi,lo,c,dp,qp,dm,qm]
theorem everyTag (t : Tag) : t ∈ tags := by cases t <;> simp [tags]
def bits := [false,true]
theorem everyBit (d : Bool) : d ∈ bits := by cases d <;> simp [bits]

def listings (r : Nat) : List Node :=
  ((box r).flatMap fun m => bits.flatMap fun d => (shapes r).flatMap fun x =>
    [low m d x,high m d x,mid m d x]) ++
  (bits.flatMap fun s => tags.flatMap fun t => (box r).flatMap fun a =>
    (box r).flatMap fun b => bits.map (lat s t a b))

theorem entry {r : Nat} {m : Int} {x : Shape} (d : Bool) (v : IsPart x)
    (a : -(r:Int) ≤ m) (b : m ≤ r) (l : x.sum ≤ r) :
    low m d x ∈ listings r ∧ high m d x ∈ listings r ∧ mid m d x ∈ listings r := by
  have g (y : Node) (h : y ∈ [low m d x,high m d x,mid m d x]) : y ∈ listings r :=
    List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨m,boxSpec a b,List.mem_flatMap.mpr
       ⟨d,everyBit _,List.mem_flatMap.mpr ⟨x,shapesSpec v l,h⟩⟩⟩))
  exact ⟨g _ (by simp),g _ (by simp),g _ (by simp)⟩

theorem slot (s : Bool) (t : Tag) (a b : Int) (d : Bool) (r : Nat)
    (h : Tiles.legal t a b d) (l : Tiles.height t a b ≤ (r:Int)) :
    lat s t a b d ∈ listings r := by
  have u := latticeBounds a b
  have g : (a.natAbs:Int)+b.natAbs ≤ r := by
    unfold Tiles.height at l
    split at l
    · omega
    · rename_i ne; have := u.2 (h.2.resolve_left ne);omega
  exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨s,everyBit _,List.mem_flatMap.mpr
    ⟨t,everyTag _,List.mem_flatMap.mpr ⟨a,boxSpec (by omega) (by omega),List.mem_flatMap.mpr
      ⟨b,boxSpec (by omega) (by omega),List.mem_map.mpr ⟨d,everyBit _,rfl⟩⟩⟩⟩⟩))

def fiber (k i n : Int) (x : Node) := valid k i x ∧ price k i x = n
theorem small (k i n : Int) : Small (fiber k i n) := by
  let r := n.natAbs+(n+shift k i).natAbs+k.natAbs+1
  refine ⟨listings r,?_⟩
  have v : n+1 ≤ (r:Int) := by unfold r;omega
  have w : n+shift k i+(k.natAbs:Int)+1 ≤ r := by unfold r;omega
  rintro x ⟨g,h⟩
  cases x with
  | low m d x =>
    have := triangleBounds m
    rw [price] at h
    exact (entry d g.2.1 (m:=m) (r:=r) (by omega) (by omega) (by omega)).1
  | high m d x =>
    have := triangleBounds (m+k)
    have e := (Lattice.raw k i m).2
    rw [price] at h
    exact (entry d g.2.1 (m:=m) (r:=r) (by omega) (by omega) (by omega)).2.1
  | mid m d x =>
    have := triangleBounds (m+k)
    have e := (Lattice.raw k i m).2
    rw [price] at h
    exact (entry d g.2 (m:=m) (r:=r) (by omega) (by omega) (by omega)).2.2
  | lat s t a b d =>
    obtain ⟨l,f,j⟩ := g
    rw [price,Tiles.energy,j,f] at h
    exact slot s t a b d r l (by split at h <;> omega)

instance (k i n : Int) : DecidablePred (fiber k i n) := fun x => by unfold fiber;infer_instance
def path (k i n : Int) :
    Match (fun x => fiber k i n x ∧ mirror k i x=x) sign := by
  apply matchSplice _ _ (main k i) _ (small k i n)
  · rintro x ⟨v,h⟩
    obtain ⟨u,r,w,c⟩ := primary k i x v
    exact ⟨⟨u,w.trans h⟩,r,c⟩
  · rintro x ⟨v,h⟩
    obtain ⟨u,r,w,c⟩ := secondary k i x v
    exact ⟨⟨u,w.trans h⟩,r,c⟩
#print axioms path
end OPAC.Network
