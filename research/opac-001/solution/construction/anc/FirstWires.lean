import CachedNine
namespace OPAC.Port.Direct
open OPAC.Strip OPAC.Port.Audit
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 20000
theorem one : g 0 [7,2]=[8,1] := by apply win;rw [fastEq];decide +kernel
theorem two : g 1 [8,1]=[6,1,1,1] := by apply win;decide +kernel
theorem three : g 1 [5,2,1,1]=[5,3,1] := by apply win;decide +kernel
#print axioms two
#print axioms three
end OPAC.Port.Direct
