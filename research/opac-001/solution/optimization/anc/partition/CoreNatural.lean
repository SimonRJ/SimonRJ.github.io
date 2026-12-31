import CorePositivity
namespace OPAC.Core.Frozen
open List

/-- An ordered orbit is named once by each of its elements, beginning
at its minimum crank. Equality of these lists enforces the same cyclic
action at every element. The last clause is replacement equivariance. -/
def Natural (m : Mask) (row : Pair → List Pair) :=
  ∀ z, Proper z →
    z∈row z ∧ Balanced tagOf (row z) ∧
    (∀ w∈row z, Proper w ∧ mass w=mass z ∧ saved m w.1=saved m z.1 ∧ row w=row z) ∧
    (∀ r, ValidQ r → row (update m r z)=(row z).map (update m r))

theorem updateTwice (m : Mask) (r s : Runners) (z : Pair) :
    update m (splice m r s) z=update m s z := by
  have : splice m z.1 (splice m r s)=splice m z.1 s := by
    apply List.map_congr_left
    intro i u
    rw [atSplice _ _ _ (List.mem_range.mp u)]
    split <;> simp_all
  simp [update,this]

theorem clearAgain (m : Mask) (r : Runners) (z : Pair) :
    clear m (update m r z)=clear m z := overwrite .. 

theorem liftBalanced {l : List Pair} (b : Balanced tagOf l) (m : Mask) (r : Runners) :
    Balanced tagOf (l.map (update m r)) := by
  rw [Balanced,List.map_map]
  exact b

noncomputable def extend {m : Mask} (P : Nonnegative m) (z : Pair) :=
  (baseRow P (clear m z)).map (update m z.1)

theorem naturality {m : Mask} (P : Nonnegative m) : Natural m (extend P) := by
  intro z h
  have b : Proper (clear m z) := updateProper m h vEmpty
  obtain ⟨u,v,w⟩ := base_spec P b (clearAgain ..)
  refine ⟨List.mem_map.mpr ⟨_,u,restore m h⟩,liftBalanced v m z.1,?_,?_⟩
  · intro y a
    obtain ⟨x,p,rfl⟩ := List.mem_map.mp a
    obtain ⟨g,s,c,r⟩ := w x p
    refine ⟨updateProper m g h.1,?_,savedUpdate m x.1 z.1,?_⟩
    · rw [restored_mass m g c h.1,s,←mass_split m h]
    · rw [extend,clearAgain,c,r,extend]
      apply List.map_congr_left
      intro a _
      exact updateTwice .. 
  · intro r _
    rw [extend,clearAgain,extend,List.map_map]
    apply List.map_congr_left
    intro a _
    exact (updateTwice m z.1 r a).trans (overwrite m z.1 r a).symm

/-- Convert between ordinary diagrams and the runner model at the
appropriate size, so replacements can change the total size. -/
def encode (x : Shape) := split10 (ample x.sum) x
def decodePair (z : Pair) := combine10 (ample (mass z)) z
def Admissible (x : Shape) := IsPart x ∧ x.sum%5=4

theorem encoded {x : Shape} (h : Admissible x) :
    Proper (encode x) ∧ mass (encode x)=x.sum ∧ decodePair (encode x)=x ∧
    tagOf (encode x)=stamp x := by
  have a := (Port.partsEq x.sum x).mpr ⟨h.1,rfl⟩
  obtain ⟨m,b,c⟩ := intoObjects (enough a) a
  obtain ⟨w,e⟩ := (proper_iff h.2).mp m
  change mass (encode x)=x.sum at e
  refine ⟨w,e,?_,?_⟩
  · rw [decodePair,e];exact combine_split h.1 (enough a)
  · exact Prod.ext b.symm c.symm

theorem decoded {z : Pair} (h : Proper z) :
    Admissible (decodePair z) ∧ (decodePair z).sum=mass z ∧ encode (decodePair z)=z ∧
    stamp (decodePair z)=tagOf z := by
  have m := (proper_iff h.2.2.2).mpr ⟨h,rfl⟩
  obtain ⟨g,p⟩ := split_combine m
  obtain ⟨a,b⟩ := (Port.partsEq ..).mp g
  change (decodePair z).sum=mass z at b
  have u : Admissible (decodePair z) := ⟨a,b ▸ h.2.2.2⟩
  have e : encode (decodePair z)=z := by rw [encode,b];exact p
  exact ⟨u,b,e,((encoded u).2.2.2).symm.trans (congrArg tagOf e)⟩

def replace (m : Mask) (r : Runners) (x : Shape) := decodePair (update m r (encode x))

def Action (m : Mask) (row : Shape → List Shape) :=
  ∀ x, Admissible x →
    x∈row x ∧ Balanced stamp (row x) ∧
    (∀ y∈row x, Admissible y ∧ y.sum=x.sum ∧
      saved m (encode y).1=saved m (encode x).1 ∧ row y=row x) ∧
    (∀ r, ValidQ r → row (replace m r x)=(row x).map (replace m r))

def transport (row : Pair → List Pair) (x : Shape) := (row (encode x)).map decodePair

theorem transported {m : Mask} {row : Pair → List Pair} (g : Natural m row) :
    Action m (transport row) := by
  intro x h
  obtain ⟨v,k,e,_⟩ := encoded h
  obtain ⟨u,b,w,t⟩ := g _ v
  refine ⟨List.mem_map.mpr ⟨_,u,e⟩,?_,?_,?_⟩
  · obtain ⟨j,y⟩ := b
    refine ⟨j,?_⟩
    rw [transport,List.map_map,←y]
    exact List.map_congr_left (fun z m => (decoded (w z m).1).2.2.2)
  · intro y a
    obtain ⟨z,m,rfl⟩ := List.mem_map.mp a
    obtain ⟨p,r,s,l⟩ := w z m
    obtain ⟨j,n,i,_⟩ := decoded p
    refine ⟨j,n.trans (r.trans k),?_,?_⟩
    · rw [i,s]
    · rw [transport,i,l];rfl
  · intro r a
    have d := decoded (updateProper m v a)
    rw [transport,replace,d.2.2.1,t _ a,transport,List.map_map,List.map_map]
    apply List.map_congr_left
    intro z mz
    simp only [Function.comp_def,replace,(decoded (w z mz).1).2.2.1]

#print axioms naturality
#print axioms transported
end OPAC.Core.Frozen
