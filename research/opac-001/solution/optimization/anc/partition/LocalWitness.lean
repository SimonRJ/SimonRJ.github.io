import ExampleReview

/-! The global minimisation and unused-edge cautions in Section 7
    both have concrete witnesses at size nine. -/
namespace OPAC.Port.Audit
set_option maxRecDepth 20000
set_option maxHeartbeats 100000000

def substituteColumns : List Nat := [0,1,3,4,2,5]
def selectedIndices : List Nat := [0,1,2,4,3,5]
def assignment (l : List Nat) := l.map (fun j => cols[j]?.getD [])
def displacement (l : List Shape) : Nat :=
  ((source0.zip l).map fun e => ((changes 9 e.1 e.2).map Int.natAbs).sum).sum

theorem cheaper :
    source0.map (choiceAt bold) = assignment selectedIndices ∧
    selectedIndices ∈ allOrders.filter permitted ∧
    substituteColumns ∈ allOrders.filter permitted ∧
    displacement (assignment selectedIndices)=16 ∧
    displacement (assignment substituteColumns)=14 := by decide +kernel

theorem threeImages :
    ((List.range 5).map (fun i => (at9 0 ([7,2],i)).1)).eraseDups.length=3 := by
  have e := congrArg (List.map Prod.fst) firstRow
  simp only [List.map_map,Function.comp_def] at e
  rw [e]
  decide +kernel

theorem missing0 : at9 3 ([9],0)=([2,1,1,1,1,1,1,1],2) := by decide +kernel
theorem missing1 : at9 3 ([9],1)=([6,3],3) := by decide +kernel
theorem missing2 : at9 3 ([9],2)=([2,1,1,1,1,1,1,1],4) := by decide +kernel
theorem missing3 : at9 3 ([9],3)=([2,1,1,1,1,1,1,1],1) := by decide +kernel
theorem missing4 : at9 3 ([9],4)=([4,2,1,1,1],0) := by decide +kernel

theorem outsideSupport :
    turn5 1 [9]=[7,1,1] ∧
    ¬ (universal false 9 3 (by simp [good])).edge ⟨[9],by decide⟩ ⟨[7,1,1],by decide⟩ := by
  have pick (F : Shape → Shape)
      (a : word5.map F = [[8,1],[6,1,1,1],[9],[7,1,1],[7,2]]) : F [9]=[7,1,1] := by
    exact congrArg (fun l : List Shape => l[3]?.getD []) a
  refine ⟨pick _ five,?_⟩
  rintro ⟨i,e⟩
  have j := congrArg Subtype.val e
  change (at9 3 ([9],i.val)).1=[7,1,1] at j
  have k : i.val<5 := i.isLt
  have avoid (F : Label → Label)
      (a : F ([9],0)=([2,1,1,1,1,1,1,1],2))
      (b : F ([9],1)=([6,3],3))
      (c : F ([9],2)=([2,1,1,1,1,1,1,1],4))
      (d : F ([9],3)=([2,1,1,1,1,1,1,1],1))
      (e : F ([9],4)=([4,2,1,1,1],0)) (t : Nat) (ht : t<5) :
      (F ([9],t)).1≠[7,1,1] := by
    have h : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 := by omega
    rcases h with h|h|h|h|h <;> rw [h] <;> simp only [a,b,c,d,e] <;> decide
  exact avoid (at9 3) missing0 missing1 missing2 missing3 missing4 i.val k j

theorem integerRanks : word5.map rank=[5,6,2,8,4] := by decide +kernel
#print axioms cheaper
#print axioms threeImages
#print axioms outsideSupport
#print axioms integerRanks
end OPAC.Port.Audit
