import ExampleTable0
namespace OPAC.Port.Audit
def proposals (rows : List (List Label)) :=
  rows.filterMap fun row => row.head?
def accepts (xs : List Label) :=
  xs.filter fun z => !(xs.any fun w => w.1 == z.1 && w.2 < z.2)
def actual := source0.map (fun x => (List.range 5).map (fun i => at9 0 (x,i)))
def wire (i j : Nat) := (row0[i-1]?.getD [])[j]?.getD ([],0)
theorem directTrace :
    actual = row0 ∧
    proposals actual = [([8,1],2),([2,2,2,1,1,1],0),([4,3,2],1),
      ([3,1,1,1,1,1,1],1),([4,3,2],3),([3,1,1,1,1,1,1],2)] ∧
    accepts (proposals actual) = [([8,1],2),([2,2,2,1,1,1],0),([4,3,2],1),([3,1,1,1,1,1,1],1)] ∧
    [wire 5 0,wire 3 3] = [([4,3,2],3),([4,4,1],4)] ∧
    [wire 6 0,wire 4 2,wire 2 1,wire 4 3,wire 2 2] =
      [([3,1,1,1,1,1,1],2),([2,2,2,1,1,1],1),([3,1,1,1,1,1,1],3),
       ([2,2,2,1,1,1],2),([5,2,1,1],0)] ∧
    (row0[5]?.getD []).all (fun z => z.1 != [5,2,1,1]) = true := by
  rw [show actual = row0 from table0]
  decide +kernel
#print axioms directTrace
end OPAC.Port.Audit
