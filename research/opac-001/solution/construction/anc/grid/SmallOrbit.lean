import GridMain

namespace OPAC.Grid.Sample

def five : List Shape := [[7,2],[2,2,2,1,1,1],[1,1,1,1,1,1,1,1,1],
  [4,1,1,1,1,1],[2,1,1,1,1,1,1,1]]
def seven : List Shape := [[4,4,4],[3,3,1,1,1,1,1,1],[3,2,2,2,1,1,1],
  [7,4,1],[8,2,2],[3,3,3,3],[6,2,1,1,1,1]]
def rotate (xs : List Shape) := xs.drop 1 ++ xs.take 1

set_option maxRecDepth 30000
set_option maxHeartbeats 15000000
theorem orbit5 : five.map (forward 5 9)=rotate five ∧
    five.map rank=[5,-4,-8,-2,-6] ∧ five.map (rankMod 5)=[0,1,2,3,4] := by decide +kernel
theorem orbit7 : seven.map (forward 7 12)=rotate seven ∧
    seven.map rank=[1,-5,-4,4,5,-1,0] ∧ seven.map (rankMod 7)=[1,2,3,4,5,6,0] := by decide +kernel
#print axioms orbit5
#print axioms orbit7
end OPAC.Grid.Sample

namespace OPAC.Grid.Sample
-- Prefix data used in the hand calculation. Words are stored backwards.
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

theorem nineCounts :
    let A := tableCap 5 9 0
    let B := tableCap 5 9 1
    A []=6 ∧ A [false,false]=6 ∧ A [true,false,false]=1 ∧
    (List.range 8).map (fun k => B (List.replicate k false))=[6,6,5,5,5,4,2,1] := by
  decide +kernel

#print axioms nineCounts
end OPAC.Grid.Sample
