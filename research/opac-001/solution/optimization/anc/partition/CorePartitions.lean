import CoreConstruct
namespace OPAC.Core
open List

theorem enough {x : Shape} {n : Nat} (m : x∈parts n) : x.length≤ample n := by
  obtain ⟨v,s⟩ := (Port.partsEq ..).mp m
  have := len_le_sum v
  unfold ample;omega

/-- The complete partition inventory maps bijectively to the complete inventory of
ordered runner partitions paired with a 10-core. The inverse is combine10. -/
theorem inventory (n : Nat) :
    ((parts n).map (split10 (ample n))).Perm (objects n) := by
  have nd : ((parts n).map (split10 (ample n))).Nodup := by
    apply List.pairwise_map.mpr
    have u : (parts n).Nodup := unique _ _ _ (by omega)
    apply List.Pairwise.imp_of_mem _ u
    intro x y mx my ne e
    have h := congrArg (combine10 (ample n)) e
    rw [combine_split ((Port.partsEq ..).mp mx).1 (enough mx),
        combine_split ((Port.partsEq ..).mp my).1 (enough my)] at h
    exact ne h
  apply (List.perm_ext_iff_of_nodup nd (objects_unique n)).mpr
  intro z
  constructor
  · intro m
    obtain ⟨x,u,rfl⟩ := List.mem_map.mp m
    exact (intoObjects (enough u) u).1
  · intro m
    exact List.mem_map.mpr ⟨_,(split_combine m).1,(split_combine m).2⟩

/-- Compute the full ordered quotient on this partition, and evaluate
both integer statistics on the original diagram. -/
def inspect (x : Shape) := (components (βset (ample x.sum) x),bg x,crank x)

theorem inventory_stats (n : Nat) :
    ((parts n).map inspect).Perm ((objects n).map observe) := by
  have h := (inventory n).map observe
  rw [List.map_map] at h
  have e : (parts n).map inspect = (parts n).map (observe ∘ split10 (ample n)) := by
    apply List.map_congr_left
    intro x m
    have s := ((Port.partsEq ..).mp m).2
    obtain ⟨_,a,b⟩ := intoObjects (enough m) m
    rw [inspect,s,a,b]; rfl
  exact e.symm ▸ h

/-- Section 12, for ordinary partitions. The order of the five positions
sets the increasing cyclic order of the five successive cranks. -/
theorem eight_partitions (i : Fin 10) :
    (∀ rs, Realised inspect (parts 34) rs →
      8 ≤ total mixed rs ∧ 16 ≤ total moves rs) ∧
    (∃ rs, Realised inspect (parts 34) rs ∧
      total mixed rs=8 ∧ total moves rs=16 ∧ ∀ r ∈ rs, kept (fixed i) r) := by
  obtain ⟨l,p,e⟩ := prepare _ (labels_unique 34) _ _ emptyLabel (boxLabel i)
  exact transfer emptyQ (boxQ i) (boxGood i).2.2 l
    (fun z m => ⟨(e z m).1,restLow z (e z m).2 (e z m).1⟩)
    (fixed i) List.eraseIdx_set_eq.symm inspect _
    ((inventory_stats 34).trans ((perm_family p).map observe))

theorem smaller_partitions (n : Nat) (h : n∈lowSizes) :
    ∃ rs, Realised inspect (parts n) rs ∧
      total mixed rs=0 ∧ total moves rs=0 ∧ ∀ r ∈ rs, kept id r := by
  obtain ⟨rs,m,a,b,t⟩ := smaller n h
  exact ⟨rs,(realised_iff ..).mpr (((realised_iff ..).mp m).trans (inventory_stats n).symm),a,b,t⟩

#print axioms inventory
#print axioms inventory_stats
#print axioms eight_partitions
#print axioms smaller_partitions
end OPAC.Core
