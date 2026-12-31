import ExampleReview
namespace OPAC.Port.Audit
open OPAC.Modified OPAC.Pick
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

def S (x : Shape) := if x=[9] ∨ conjugate x=[9] then conjugate x else x
theorem exchangeEq (x : Part 9) : (exchange x).val=S x.val := by
  unfold exchange S;change (if x.val=[9] ∨ conjugate x.val=[9] then transpose x else x).val=_
  split <;> rfl
def outputs (x : Shape) := (List.range 5).map fun i => M 9 (S (at9 1 (S x,i)).1)
def stuck : Shape := [3,1,1,1,1,1,1]
def repair : Shape := [3,2,1,1,1,1]
theorem blocked : outputs stuck=[2,7,7,2,7] := by
  have tab : (List.range 5).map (fun i => at9 1 (S stuck,i)) = row1[4]?.getD [] := by
    rw [show S stuck=[3,1,1,1,1,1,1] by decide +kernel]
    exact congrArg (fun l : List (List Label) => l[4]?.getD []) table1
  have v := congrArg (List.map fun z : Label => M 9 (S z.1)) tab
  rw [List.map_map] at v
  exact v.trans (by decide +kernel)
theorem impossible (i : Nat) (hi : i<5) :
    let a := M 9 (S (at9 1 (S stuck,i)).1)
    a-M 9 stuck≠1 ∧ a-M 9 stuck≠ -4 := by
  have t : ∀ a ∈ outputs stuck, a-M 9 stuck≠1 ∧ a-M 9 stuck≠ -4 := by
    rw [blocked];decide +kernel
  exact t _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)

def forward0 := (sortBy priority wires0).map (fun e => (S e.1.val,S e.2.val))
def forward1 := (sortBy priority wires1).map (fun e => (S e.1.val,S e.2.val))
theorem supported0 (p : Shape × Shape) : p ∈ forward0 ↔
    ∃ x y, net0.edge x y ∧ (S x.val,S y.val)=p := by
  unfold forward0
  rw [←rules0,List.mem_map]
  constructor
  · rintro ⟨⟨x,y⟩,g,e⟩;exact ⟨x,y,(memGraph _ _ _ _).mp g,e⟩
  · rintro ⟨x,y,g,e⟩;exact ⟨(x,y),(memGraph _ _ _ _).mpr g,e⟩
theorem supported1 (p : Shape × Shape) : p ∈ forward1 ↔
    ∃ x y, net1.edge x y ∧ (S x.val,S y.val)=p := by
  unfold forward1
  rw [←rules1,List.mem_map]
  constructor
  · rintro ⟨⟨x,y⟩,g,e⟩;exact ⟨x,y,(memGraph _ _ _ _).mp g,e⟩
  · rintro ⟨x,y,g,e⟩;exact ⟨(x,y),(memGraph _ _ _ _).mpr g,e⟩

def omitted (e f : List (Shape × Shape)) := sample.flatMap fun l =>
  [(l[0]?.getD [],l[1]?.getD [])].filter (fun p => decide (p ∉ e)) ++
  [(l[1]?.getD [],l[2]?.getD [])].filter (fun p => decide (p ∉ f))
theorem exactlyOne : omitted forward0 forward1=[(stuck,repair)] ∧
    M 9 repair-M 9 stuck=1 ∧ sample.length*2=12 := by
  unfold forward0 forward1
  rw [ordered0,ordered1]
  decide +kernel

#print axioms blocked
#print axioms impossible
#print axioms supported0
#print axioms supported1
#print axioms exactlyOne
end OPAC.Port.Audit
