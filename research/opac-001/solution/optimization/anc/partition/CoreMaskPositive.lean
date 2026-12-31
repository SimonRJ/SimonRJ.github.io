import CoreBoundary
namespace OPAC.Core.Frozen
open List

theorem rows_to_intervals (rs : List (List Pair)) (h : ∀ r∈rs, Balanced tagOf r) :
    ∃ l, rs.flatten.map tagOf=intervals l := by
  induction rs with
  | nil => exact ⟨[],rfl⟩
  | cons r rs ih =>
    obtain ⟨x,e⟩ := h r (by simp)
    obtain ⟨l,u⟩ := ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
    exact ⟨x::l,by rw [List.flatten_cons,List.map_append,e,u];rfl⟩

/-- Restriction to empty selected runners recovers a polynomial
with nonnegative coefficients in each BG-rank and full crank. -/
theorem natural_positive {m : Mask} {row : Pair → List Pair} (h : Natural m row) :
    Nonnegative m := by
  intro n b
  let groups := distinct ((blank m n).map row)
  have group_mem (r : List Pair) (t : r∈groups) :
      Balanced tagOf r ∧ ∀ y∈r, y∈blank m n ∧ row y=r := by
    obtain ⟨x,a,rfl⟩ := List.mem_map.mp ((distinct_iff _ _).mp t)
    obtain ⟨⟨v,k⟩,e⟩ := (blank_iff m b).mp a
    obtain ⟨_,w,c,q⟩ := h x v
    have f : row x=(row x).map (clear m) := (congrArg row e.symm).trans (q emptyQ vEmpty)
    refine ⟨w,?_⟩
    intro y u
    obtain ⟨s,l,_,p⟩ := c _ u
    refine ⟨(blank_iff m b).mpr ⟨⟨s,l.trans k⟩,?_⟩,p⟩
    rw [f] at u
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp u
    exact clearAgain ..
  have uniqueGroups : groups.flatten.Nodup := by
    apply List.pairwise_flatten.mpr
    refine ⟨fun r t => balancedDistinct (group_mem r t).1,?_⟩
    apply List.Pairwise.imp_of_mem _ (show groups.Nodup from distinct_unique _)
    intro r s u v e x a y g f
    subst y
    exact e (((group_mem r u).2 x a).2.symm.trans ((group_mem s v).2 x g).2)
  have p : groups.flatten.Perm (blank m n) := by
    apply (List.perm_ext_iff_of_nodup uniqueGroups
      (List.Pairwise.filter _ (objects_unique _))).mpr
    intro x
    constructor
    · intro u
      obtain ⟨r,t,a⟩ := List.mem_flatten.mp u
      exact ((group_mem r t).2 x a).1
    · intro u
      exact List.mem_flatten.mpr ⟨row x,(distinct_iff _ _).mpr (List.mem_map_of_mem u),
        (h x ((blank_iff m b).mp u).1.1).1⟩
  obtain ⟨l,w⟩ := rows_to_intervals groups (fun r t => (group_mem r t).1)
  exact ⟨l,by rw [←w];exact p.symm.map _⟩

theorem coefficient_boundary (P : Charges.LatticePositivity) (m : Mask) :
    Positive m ↔ number m≤9 := by
  rw [positive_iff]
  constructor
  · exact fun h => necessary (transported (naturality h))
  · intro h
    obtain ⟨i,u,e⟩ := free h
    have f : Positive (except i) := by
      intro n v j
      obtain ⟨c,t⟩ := P n v j
      exact ⟨c,fun k => ((Charges.coefficients u v).count_eq (j,k)).trans (t k)⟩
    exact natural_positive (restrict_natural e (naturality ((positive_iff _).mp f)))

#print axioms coefficient_boundary
end OPAC.Core.Frozen
