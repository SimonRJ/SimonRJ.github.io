import CoreRepair
namespace OPAC.Core
open List

variable {A B F G : Type}

/-- Rearrange actual objects, retaining all occurrences even when the
observable is many-to-one. -/
theorem relabel (f : A → B) {xs : List A} {ys : List B} (h : (xs.map f).Perm ys) :
    ∃ zs : List A, zs.Perm xs ∧ zs.map f = ys := by
  induction ys generalizing xs with
  | nil =>
    exact ⟨xs, .refl _, h.eq_nil⟩
  | cons y ys ih =>
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp (h.mem_iff.mpr (List.mem_cons_self ..))
    obtain ⟨s,t,rfl⟩ := List.append_of_mem ma
    have p : (a::(s++t)).Perm (s++a::t) := List.perm_middle.symm
    obtain ⟨l,q,e⟩ := ih (((p.map f).trans h).cons_inv)
    exact ⟨a::l,(q.cons a).trans p,by rw [List.map_cons,e]⟩

/-- Cut a list into non-overlapping rows with prescribed observations. -/
theorem groupByRows (f : A → B) {xs : List A} {ys : List (List B)}
    (h : xs.map f = ys.flatten) :
    ∃ zs : List (List A), zs.flatten = xs ∧ zs.map (List.map f) = ys := by
  induction ys generalizing xs with
  | nil =>
    exact ⟨[],(List.map_eq_nil_iff.mp h).symm,rfl⟩
  | cons y ys ih =>
    rw [List.flatten_cons] at h
    obtain ⟨l,q,e⟩ := ih (xs := xs.drop y.length) (by rw [List.map_drop,h,List.drop_left])
    exact ⟨xs.take y.length :: l, by rw [List.flatten_cons,q,List.take_append_drop],
      by rw [List.map_cons,List.map_take,h,List.take_left,e]⟩

/-- Each row reads as one ordered 5-cycle. All the objects are used once,
and the observable records the quotient, BG-rank and integer crank. -/
def Realised (see : A → F × Key) (objects : List A) (rs : List (Run F)) :=
  ∃ rows : List (List A), rows.flatten.Perm objects ∧
    rows.map (List.map see) = rs.map positions

theorem realised_iff (see : A → F × Key) (objects : List A) (rs : List (Run F)) :
    Realised see objects rs ↔ (rs.flatMap positions).Perm (objects.map see) := by
  constructor
  · rintro ⟨rows,p,e⟩
    have q := p.map see
    rw [List.map_flatten,e] at q
    exact q
  · intro h
    obtain ⟨zs,p,e⟩ := relabel see h.symm
    obtain ⟨rows,q,u⟩ := groupByRows see (ys := rs.map positions) e
    exact ⟨rows,q ▸ p,u⟩

def family (l : List (F × Nat)) :=
  l.flatMap (fun z => (cores z.2).map (Prod.mk z.1))

def observe (z : F × Shape) : F × Key := (z.1,bg z.2,crank z.2)

theorem family_map (l : List (F × Nat)) :
    (family l).map observe = tailEntries l := by
  simp [family,tailEntries,List.map_flatMap,List.map_map,Function.comp_def,keys,observe,tag]

variable [DecidableEq F]

/-- Any verified classification with the given inventory transfers both
minima to cycles on the classified objects. -/
theorem transfer (x y : F) (xy : x≠y) (l : List (F × Nat))
    (rest : ∀ z ∈ l, z.1 ≠ x ∧ z.2 ∈ lowSizes)
    (keep : F → G) (same : keep x=keep y)
    (see : A → F × Key) (objects : List A)
    (inventory : (objects.map see).Perm
      ((family ((x,34)::(y,24)::l)).map observe)) :
    (∀ rs, Realised see objects rs →
      8 ≤ total mixed rs ∧ 16 ≤ total moves rs) ∧
    (∃ rs, Realised see objects rs ∧
      total mixed rs=8 ∧ total moves rs=16 ∧ ∀ r ∈ rs, kept keep r) := by
  rw [family_map] at inventory
  change (objects.map see).Perm (tag x (keys 34) ++ (tag y (keys 24) ++ tailEntries l)) at inventory
  rw [←List.append_assoc] at inventory
  obtain ⟨lb,rs,p,m,c,k⟩ := sharp x y xy l rest keep same
  exact ⟨fun rs h => lb rs (((realised_iff ..).mp h).trans inventory),
    rs,(realised_iff ..).mpr (p.trans inventory.symm),m,c,k⟩

theorem sharpOnPairs (x y : F) (xy : x≠y) (l : List (F × Nat))
    (rest : ∀ z ∈ l, z.1 ≠ x ∧ z.2 ∈ lowSizes)
    (keep : F → G) (same : keep x=keep y) :
    let objects := family ((x,34)::(y,24)::l)
    (∀ rs, Realised observe objects rs →
      8 ≤ total mixed rs ∧ 16 ≤ total moves rs) ∧
    (∃ rs, Realised observe objects rs ∧
      total mixed rs=8 ∧ total moves rs=16 ∧ ∀ r ∈ rs, kept keep r) :=
  transfer x y xy l rest keep same _ _ (.refl _)

theorem smallOnPairs (l : List (F × Nat))
    (h : ∀ z ∈ l, z.2 ∈ lowSizes) :
    ∃ rs, Realised observe (family l) rs ∧
      total mixed rs=0 ∧ total moves rs=0 ∧ ∀ r ∈ rs, kept id r := by
  refine ⟨tailRows l, (realised_iff ..).mpr ?_, (tailCost l).1, (tailCost l).2, tailKept l id⟩
  rw [family_map]
  exact tailSlots l h

#print axioms realised_iff
#print axioms transfer
#print axioms sharpOnPairs
#print axioms smallOnPairs
end OPAC.Core
