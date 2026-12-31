import ModifiedRank
open OPAC
namespace OPAC.Modified

-- Cycles start at residue zero, not necessarily the least integer rank.
def sample : Rows := [
  [[7,2],[8,1],[9],[6,2,1],[7,1,1]],
  [[5,1,1,1,1],[5,2,1,1],[5,3,1],[3,2,2,1,1],[4,2,1,1,1]],
  [[4,3,1,1],[4,3,2],[5,2,2],[5,4],[6,3]],
  [[4,2,2,1],[2,2,2,1,1,1],[2,2,2,2,1],[3,3,1,1,1],[3,3,2,1]],
  [[3,3,3],[4,4,1],[6,1,1,1],[4,1,1,1,1,1],[3,2,2,2]],
  [[2,2,1,1,1,1,1],[3,1,1,1,1,1,1],[3,2,1,1,1,1],
    [1,1,1,1,1,1,1,1,1],[2,1,1,1,1,1,1,1]]]

def reverseRow (row : List Shape) : List Shape :=
  match row with
  | [] => []
  | x :: xs => conjugate x :: xs.reverse.map conjugate

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

theorem sampleCover (x : Shape) : x ∈ sample.flatten ↔ IsPart x ∧ x.sum = 9 := by
  have e : sample.flatten ⊆ parts 9 ∧ parts 9 ⊆ sample.flatten := by decide +kernel
  rw [← Port.partsEq]
  exact ⟨fun h => e.1 h, fun h => e.2 h⟩

theorem distinct : sample.flatten.Nodup := by decide +kernel

theorem reversal : ∀ row ∈ sample, reverseRow row ∈ sample := by decide +kernel

theorem integerRanks : sample.map (fun row => row.map (M 9)) =
    [[5,6,7,3,4], [0,1,2,-2,-1], [0,1,2,3,4], [0,-4,-3,-2,-1],
     [0,1,2,-2,-1], [-5,-4,-3,-7,-6]] := by decide +kernel

#print axioms sampleCover
#print axioms distinct
#print axioms reversal
#print axioms integerRanks
end OPAC.Modified
