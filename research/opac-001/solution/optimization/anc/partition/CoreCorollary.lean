import CoreNatural
namespace OPAC.Core.Frozen
open List

theorem balancedDistinct {A : Type} {tag : A → Key} {l : List A}
    (b : Balanced tag l) : l.Nodup := by
  obtain ⟨⟨j,s⟩,e⟩ := b
  have h : (l.map tag).Nodup := by
    rw [e]
    simp [interval] <;> omega
  exact List.Pairwise.imp (fun w r => w (congrArg tag r)) (List.pairwise_map.mp h)

def groups (row : Shape → List Shape) (n : Nat) := distinct ((parts n).map row)

theorem groups_perm {m : Mask} {row : Shape → List Shape}
    (h : Action m row) {n : Nat} (b : n%5=4) :
    (groups row n).flatten.Perm (parts n) := by
  have group_mem (r : List Shape) (t : r∈groups row n) :
      Balanced stamp r ∧ ∀ y∈r, y∈parts n ∧ row y=r := by
    obtain ⟨x,a,rfl⟩ := List.mem_map.mp ((distinct_iff _ _).mp t)
    obtain ⟨v,k⟩ := (Port.partsEq ..).mp a
    obtain ⟨_,w,c,_⟩ := h x ⟨v,by rw [k];exact b⟩
    refine ⟨w,?_⟩
    intro y u
    obtain ⟨s,e,_,p⟩ := c _ u
    exact ⟨(Port.partsEq ..).mpr ⟨s.1,e.trans k⟩,p⟩
  have uniqueGroups : (groups row n).flatten.Nodup := by
    apply List.pairwise_flatten.mpr
    refine ⟨fun r t => balancedDistinct (group_mem r t).1,?_⟩
    apply List.Pairwise.imp_of_mem _ (show (groups row n).Nodup from distinct_unique _)
    intro r s u v e x a y g f
    subst y
    exact e (((group_mem r u).2 x a).2.symm.trans ((group_mem s v).2 x g).2)
  apply (List.perm_ext_iff_of_nodup uniqueGroups (unique _ _ _ (by omega))).mpr
  intro x
  constructor
  · intro u
    obtain ⟨r,t,a⟩ := List.mem_flatten.mp u
    exact ((group_mem r t).2 x a).1
  · intro u
    obtain ⟨v,k⟩ := (Port.partsEq ..).mp u
    exact List.mem_flatten.mpr ⟨row x,(distinct_iff _ _).mpr (List.mem_map_of_mem u),
      (h x ⟨v,by rw [k];exact b⟩).1⟩

theorem frozen_group {m : Mask} {row : Shape → List Shape}
    (h : Action m row) (full : 9<number m) {r : List Shape} (a : r∈groups row 34) :
    ∃ run : Run Runners, r.map inspect=positions run ∧ mixed run=0 := by
  obtain ⟨x,u,rfl⟩ := List.mem_map.mp ((distinct_iff _ _).mp a)
  obtain ⟨v,s⟩ := (Port.partsEq ..).mp u
  have g : Admissible x := ⟨v,by rw [s]⟩
  obtain ⟨_,⟨k,e⟩,p,_⟩ := h x g
  refine ⟨pureRun (encode x).1 k,?_,by simp [mixed,pureRun]⟩
  have w : (row x).map inspect = tag (encode x).1 ((row x).map stamp) := by
    rw [tag,List.map_map]
    apply List.map_congr_left
    intro y t
    obtain ⟨d,_,q,_⟩ := p _ t
    rw [savedAll full (encoded d).1.1,savedAll full (encoded g).1.1] at q
    exact congrArg (fun z => (z,stamp y)) q
  rw [w,e];rfl

theorem frozen_rows {m : Mask} {row : Shape → List Shape}
    (h : Action m row) (full : 9<number m)
    (rows : List (List Shape)) (u : ∀ r∈rows, r∈groups row 34) :
    ∃ rs : List (Run Runners), rows.map (List.map inspect)=rs.map positions ∧ total mixed rs=0 := by
  induction rows with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons r rows ih =>
    obtain ⟨x,a,b⟩ := frozen_group h full (u r (by simp))
    obtain ⟨rs,p,e⟩ := ih (fun s t => u s (List.mem_cons_of_mem _ t))
    exact ⟨x::rs,by rw [List.map_cons,List.map_cons,a,p],by rw [total_cons,b,e];decide⟩

theorem necessary {m : Mask} {row : Shape → List Shape} (a : Action m row) :
    number m≤9 := by
  apply Classical.byContradiction
  intro w
  obtain ⟨rs,p,h⟩ := frozen_rows a (by omega) (groups row 34) (fun _ t => t)
  have t := (eight_partitions 0).1 rs ⟨_,groups_perm a (by decide),p⟩
  omega

/-- The all-size corollary, with only the positive-coefficient
direction of the cited result as an explicit input. The converse
uses the size-34 obstruction and no external theorem. -/
theorem corollary (m : Mask) (X : number m≤9 → Nonnegative m) :
    (∃ row : Shape → List Shape, Action m row) ↔ number m≤9 := by
  constructor
  · rintro ⟨_,a⟩
    exact necessary a
  · intro b
    exact ⟨_,transported (naturality (X b))⟩

#print axioms necessary
#print axioms corollary
end OPAC.Core.Frozen
