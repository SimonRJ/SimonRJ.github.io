import LocalCounts
import LocalPartner
/-! The labelled degrees, Hall bound and the first half of the cycle. -/
namespace OPAC.Local
open Port Port.Dihedral
variable {A B I : Type}

theorem inputUnique (L : Lift A B I) (x y : A × I) (e : L.f x=L.f y) : x=y := by
  simpa only [L.left] using congrArg L.g e

theorem labelledDegrees (L : Lift A B I) (s : List A) (i : List I)
    (d : s.Nodup) (e : i.Nodup) (full : ∀ j, j∈i) :
    let images := (product s i).map L.f
    images.Nodup ∧ images.length=s.length*i.length ∧
    ∀ y, y∈images ↔ (L.g y).1∈s := by
  dsimp only
  refine ⟨List.pairwise_map.mpr (List.Pairwise.imp
    (fun {x y} ne h => ne (inputUnique L x y h)) (productNodup d e)),
    by rw [List.length_map,productLength],?_⟩
  intro y
  constructor
  · intro h
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp h
    rw [L.left]
    obtain ⟨a,u,j⟩ := List.mem_flatMap.mp m
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp j
    exact u
  · intro h
    exact List.mem_map.mpr ⟨L.g y,List.mem_flatMap.mpr ⟨_,h,List.mem_map.mpr
      ⟨(L.g y).2,full _,rfl⟩⟩,L.right _⟩

theorem hall (L : Lift A B I) (s : List A) (t : List B) (i : List I)
    (d : s.Nodup) (e : i.Nodup) (full : ∀ j, j∈i) (j : I)
    (all : ∀ x∈s, ∀ y, L.edge x y → y∈t) :
    s.length*i.length ≤ t.length*i.length ∧ s.length ≤ t.length := by
  obtain ⟨nd,w,m⟩ := labelledDegrees L s i d e full
  have sub : (product s i).map L.f ⊆ product t i := by
    intro y h
    have u := (m y).mp h
    have z := all (L.g y).1 u y.1 ⟨(L.g y).2,congrArg Prod.fst (L.right y)⟩
    exact List.mem_flatMap.mpr ⟨y.1,z,List.mem_map.mpr ⟨y.2,full _,rfl⟩⟩
  have q := nd.length_le_of_subset sub
  rw [w,productLength] at q
  exact ⟨q,Nat.le_of_mul_le_mul_right q (List.length_pos_of_mem (full j))⟩

theorem equalSides (L : Lift A B I) (s : List A) (t : List B) (i : List I)
    (d : s.Nodup) (u : t.Nodup) (e : i.Nodup) (full : ∀ j, j∈i) (j : I)
    (a : ∀ x, x∈s) (b : ∀ y, y∈t) : s.length=t.length :=
  Nat.le_antisymm (hall L s t i d e full j (fun _ _ _ _ => b _)).2
    (hall L.inverse t s i u e full j (fun _ _ _ _ => a _)).2

namespace Forward
variable {s : Bool} {n : Nat} (h : good s n)

theorem direct (r : Nat) (l : 2*r < modN s) : route s n h r=ladder s n h r := by
  rw [route,dite_eq_right (by omega)]

theorem initialSteps (r : Nat) (l : r<modN s/2) (x : Seed s n) :
    let a := (ladder s n h r).go x
    let y := (adj s n h r).go a
    (system s n h).atR r x=forget a ∧
    (system s n h).turn ((system s n h).atR r x)=forget y ∧
    (universal s n r h).edge a y ∧
    y=localGo (r:=r) h a := by
  have a : 2*r<modN s := by omega
  have b : 2*(r+1)<modN s := by cases s <;> simp [modN] at * <;> omega
  dsimp only
  refine ⟨?_,?_,(adjLaws h _ ((adj s n h r).go ((ladder s n h r).go x))).1,?_⟩
  · change forget ((route s n h r).go x)=_
    rw [direct h r a]
  · rw [Frame.turn,(system s n h).index _ (by omega),(system s n h).retract _ (by omega),
      Nat.mod_eq_of_lt (show r+1<modN s by omega)]
    change forget ((route s n h (r+1)).go x)=_
    rw [direct h (r+1) b,ladder]
    rfl
  · rw [(componentLaw h r).1]

end Forward
#print axioms labelledDegrees
#print axioms hall
#print axioms equalSides
#print axioms Forward.initialSteps
end OPAC.Local
