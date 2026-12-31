import FirstWires
import NineCycle
namespace OPAC.Port.Direct
theorem signedNine :
    turn5 1 [7,2]=[8,1] ∧ turn5 1 [8,1]=[6,1,1,1] ∧
    turn5 1 [6,1,1,1]=[3,2,2,1,1] ∧ turn5 1 [3,2,2,1,1]=[4,2,1,1,1] ∧
    turn5 1 [4,2,1,1,1]=[7,2] := cycleProof one two three

theorem nineRanks :
    [[7,2],[8,1],[6,1,1,1],[3,2,2,1,1],[4,2,1,1,1]].map rank=[5,6,2,-2,-1] := by
  decide +kernel
#print axioms signedNine
#print axioms nineRanks
end OPAC.Port.Direct
