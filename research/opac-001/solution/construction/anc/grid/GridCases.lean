import Transport
import Obstruction
namespace OPAC.Grid.Obstruction
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
theorem fiveA : tri 5 14 (transport 5 14) 0 2 4
    [7,7] [3,3,3,2,2,1] [7,6,1] [3,3,3,1,1,1,1,1] := by decide +kernel
theorem fiveB : tri 5 14 (transport 5 14) 0 4 2
    [7,7] [4,3,3,3,1] [6,6,1,1] [4,4,3,3] := by decide +kernel
theorem sevenA : tri 7 12 (transport 7 12) 1 0 5
    [4,4,4] [6,2,1,1,1,1] [3,3,3,2,1] [6,3,1,1,1] := by decide +kernel
theorem sevenB : tri 7 12 (transport 7 12) 1 5 0
    [4,4,4] [7,5] [4,4,2,2] [5,5,1,1] := by decide +kernel
universe u
theorem five {α : Type u} (S T : Int → Shape → α) : ¬separate 5 14 (transport 5 14) S T :=
  criterion fiveA fiveB (by decide) S T
theorem seven {α : Type u} (S T : Int → Shape → α) : ¬separate 7 12 (transport 7 12) S T :=
  criterion sevenA sevenB (by decide) S T
#print axioms five
#print axioms seven
end OPAC.Grid.Obstruction
