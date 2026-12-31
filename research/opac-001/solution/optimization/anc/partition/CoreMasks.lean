import CorePartitions
namespace OPAC.Core.Frozen
open List

abbrev Mask := Nat → Bool
def number (m : Mask) := ((List.range 10).filter m).length
def ValidQ (q : Runners) := q.length=10 ∧ Good q
abbrev Pair := Runners × Shape
def mass (z : Pair) := z.2.sum+10*weight z.1
def tagOf (z : Pair) := stamp z.2
def Proper (z : Pair) := ValidQ z.1 ∧ IsPart z.2 ∧ Closed (beads z.2) ∧ mass z%5=4

theorem proper_iff {z : Pair} {n : Nat} (u : n%5=4) :
    z ∈ objects n ↔ Proper z ∧ mass z=n := by
  rw [objects_iff n z.1 z.2]
  unfold Proper ValidQ mass Closed
  grind

def splice (m : Mask) (q r : Runners) :=
  (List.range 10).map (fun i => if m i then atRunner r i else atRunner q i)
def update (m : Mask) (r : Runners) (z : Pair) : Pair := (splice m z.1 r,z.2)
def clear (m : Mask) := update m emptyQ
def saved (m : Mask) (q : Runners) := splice m emptyQ q

theorem vEmpty : ValidQ emptyQ :=
  ⟨rfl, by simp [emptyQ,Good,IsPart,Valid]⟩

theorem spliceValid {q r : Runners} (m : Mask) (g : ValidQ q) (h : ValidQ r) :
    ValidQ (splice m q r) := by
  refine ⟨by simp [splice],?_⟩
  intro x u
  obtain ⟨i,b,rfl⟩ := List.mem_map.mp u
  split
  · exact h.2 _ (runner_mem h.1 i (List.mem_range.mp b))
  · exact g.2 _ (runner_mem g.1 i (List.mem_range.mp b))

theorem updateProper (m : Mask) {r : Runners} {z : Pair} (h : Proper z) (g : ValidQ r) :
    Proper (update m r z) := by
  obtain ⟨q,v,e,k⟩ := h
  refine ⟨spliceValid m q g,v,e,?_⟩
  dsimp [mass,update] at k ⊢
  omega

theorem atSplice (m : Mask) (q r : Runners) {i : Nat} (h : i<10) :
    atRunner (splice m q r) i = if m i then atRunner r i else atRunner q i := by
  rw [atRunner,splice,List.getElem?_map,List.getElem?_range h]
  rfl

theorem enumerate {q : Runners} (h : q.length=10) :
    (List.range 10).map (atRunner q) = q := by
  apply List.ext_getElem (by simp [h])
  intro i _ u
  rw [List.getElem_map,List.getElem_range,atRunner,List.getElem?_eq_getElem u]
  rfl

theorem override (m : Mask) (q r s : Runners) :
    splice m (splice m q r) s=splice m q s := by
  apply List.map_congr_left
  intro i u
  rw [atSplice _ _ _ (List.mem_range.mp u)]
  split <;> simp_all

theorem overwrite (m : Mask) (r s : Runners) (z : Pair) :
    update m s (update m r z) = update m s z := by
  simp [update,override]

theorem restore (m : Mask) {z : Pair} (g : Proper z) :
    update m z.1 (clear m z) = z := by
  rw [clear,overwrite]
  have e : splice m z.1 z.1=z.1 := by
    simp only [splice,ite_self]
    exact enumerate g.1.1
  simp [update,e]

theorem savedUpdate (m : Mask) (q r : Runners) :
    saved m (splice m q r)=saved m r := by
  unfold saved
  apply List.map_congr_left
  intro i u
  rw [atSplice _ _ _ (List.mem_range.mp u)]
  split <;> simp_all

theorem savedAll {m : Mask} (n : 9<number m) {q : Runners} (v : ValidQ q) :
    saved m q=q := by
  have h := (List.filter_append_perm m (List.range 10)).length_eq
  rw [List.length_append,List.length_range] at h
  unfold number at n
  have z : ((List.range 10).filter fun i => !(m i))=[] := List.eq_nil_of_length_eq_zero (by omega)
  have b := List.filter_eq_nil_iff.mp z
  unfold saved splice
  apply Eq.trans _ (enumerate v.1)
  apply List.map_congr_left
  intro i u
  have := b i u
  simp at this
  simp [this]

theorem sum_split (m : Mask) (q : Runners) (l : List Nat) :
    weight (l.map (atRunner q)) =
      weight (l.map fun i => if m i then atRunner emptyQ i else atRunner q i) +
      weight (l.map fun i => if m i then atRunner q i else atRunner emptyQ i) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have e : atRunner emptyQ i=[] := by
      simp only [atRunner,emptyQ,List.getElem?_replicate]
      split <;> rfl
    simp only [weight,List.map_cons,List.sum_cons,e] at ih ⊢
    split <;> simp only [List.sum_nil] <;> omega

theorem mass_split (m : Mask) {z : Pair} (h : Proper z) :
    mass z=mass (clear m z)+10*weight (saved m z.1) := by
  have e := sum_split m z.1 (List.range 10)
  rw [enumerate h.1.1] at e
  change weight z.1=weight (splice m z.1 emptyQ)+weight (saved m z.1) at e
  dsimp [mass,clear,update]
  omega

theorem restored_mass (m : Mask) {z : Pair} {r : Runners}
    (h : Proper z) (b : clear m z=z) (g : ValidQ r) :
    mass (update m r z)=mass z + 10*weight (saved m r) := by
  have e := mass_split m (updateProper m h g)
  rw [show clear m (update m r z)=z from (overwrite ..).trans b,
    show saved m (update m r z).1=saved m r from savedUpdate ..] at e
  exact e

#print axioms restored_mass
end OPAC.Core.Frozen
