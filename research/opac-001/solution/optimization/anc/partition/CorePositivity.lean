import CoreMasks
namespace OPAC.Core.Frozen
open List

/-- Partitions with the specified components empty. -/
def blank (m : Mask) (n : Nat) :=
  (objects n).filter (fun z => decide (clear m z=z))

/-- Coefficient form of the cited positivity input. Each (j,s) on the
right stands for a unit coefficient of u^j z^s in the quotient by [5]_z.
This is a hypothesis, not an assertion that Xiong's proof was formalised. -/
def Nonnegative (m : Mask) :=
  ∀ n : Nat, n%5=4 → ∃ starts : List Key,
    ((blank m n).map tagOf).Perm (intervals starts)

theorem blank_iff (m : Mask) {n : Nat} {z : Pair} (h : n%5=4) :
    z∈blank m n ↔ (Proper z ∧ mass z=n) ∧ clear m z=z := by
  simp only [blank,List.mem_filter,decide_eq_true_eq,proper_iff h]

def Balanced {A : Type} (tag : A → Key) (row : List A) :=
  ∃ k, row.map tag = interval k

def Packing (m : Mask) (n : Nat) (rows : List (List Pair)) :=
  rows.flatten.Perm (blank m n) ∧ ∀ row ∈ rows, Balanced tagOf row

theorem pack {m : Mask} (P : Nonnegative m) (n : Nat) (h : n%5=4) :
    ∃ rows, Packing m n rows := by
  obtain ⟨starts,e⟩ := P n h
  obtain ⟨l,p,w⟩ := relabel tagOf e
  obtain ⟨rows,t,g⟩ := groupByRows tagOf (ys:=starts.map interval) w
  refine ⟨rows,t ▸ p,?_⟩
  intro row a
  have u := List.mem_map_of_mem (f:=List.map tagOf) a
  rw [g] at u
  obtain ⟨k,_,v⟩ := List.mem_map.mp u
  exact ⟨k,v.symm⟩

theorem uniqueRow {A : Type} {rows : List (List A)} (n : rows.flatten.Nodup)
    {x y : List A} {z : A} (a : x∈rows) (b : y∈rows) (u : z∈x) (v : z∈y) :
    x=y := by
  induction rows with
  | nil => simp at a
  | cons r rs ih =>
    rw [List.flatten_cons,List.nodup_append] at n
    rcases List.mem_cons.mp a with rfl|aa <;> rcases List.mem_cons.mp b with rfl|bb
    · rfl
    · exact False.elim (n.2.2 _ u _ (List.mem_flatten.mpr ⟨_,bb,v⟩) rfl)
    · exact False.elim (n.2.2 _ v _ (List.mem_flatten.mpr ⟨_,aa,u⟩) rfl)
    · exact ih n.2.1 aa bb

noncomputable def chooseRows {m : Mask} (P : Nonnegative m) (n : Nat) :=
  if h : n%5=4 then Classical.choose (pack P n h) else []

theorem chosen {m : Mask} (P : Nonnegative m) {n : Nat} (h : n%5=4) :
    Packing m n (chooseRows P n) := by
  rw [chooseRows,dite_eq_left h];exact Classical.choose_spec (pack P n h)

noncomputable def locate (rows : List (List Pair)) (z : Pair) :=
  if h : z ∈ rows.flatten then Classical.choose (List.mem_flatten.mp h) else []

theorem located {rows : List (List Pair)} {z : Pair} (h : z∈rows.flatten) :
    locate rows z ∈ rows ∧ z∈locate rows z := by
  rw [locate,dite_eq_left h];exact Classical.choose_spec (List.mem_flatten.mp h)

noncomputable def baseRow {m : Mask} (P : Nonnegative m) (z : Pair) :=
  locate (chooseRows P (mass z)) z

theorem base_spec {m : Mask} (P : Nonnegative m) {z : Pair} (h : Proper z) (b : clear m z=z) :
    z∈baseRow P z ∧ Balanced tagOf (baseRow P z) ∧
    ∀ w ∈ baseRow P z, Proper w ∧ mass w=mass z ∧ clear m w=w ∧ baseRow P w=baseRow P z := by
  obtain ⟨p,g⟩ := chosen P h.2.2.2
  have u := p.mem_iff.mpr ((blank_iff m h.2.2.2).mpr ⟨⟨h,rfl⟩,b⟩)
  obtain ⟨x,y⟩ := located u
  refine ⟨y,g _ x,?_⟩
  intro w t
  have a := List.mem_flatten.mpr ⟨_,x,t⟩
  obtain ⟨⟨v,e⟩,j⟩ := (blank_iff m h.2.2.2).mp (p.mem_iff.mp a)
  refine ⟨v,e,j,?_⟩
  rw [baseRow,e]
  have d : (blank m (mass z)).Nodup := List.Pairwise.filter _ (objects_unique _)
  exact uniqueRow (p.symm.nodup d) (located a).1 x (located a).2 t

#print axioms base_spec
end OPAC.Core.Frozen
