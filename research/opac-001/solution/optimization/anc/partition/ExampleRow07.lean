import ExampleFour
namespace OPAC.Port.Audit
set_option maxRecDepth 20000
set_option maxHeartbeats 100000000
theorem cell1_05 : at9 1 ([5, 2, 1, 1], 0) = ([5, 3, 1], 3) := by decide +kernel
theorem cell1_06 : at9 1 ([5, 2, 1, 1], 1) = ([3, 2, 1, 1, 1, 1], 3) := by decide +kernel
theorem cell1_07 : at9 1 ([5, 2, 1, 1], 2) = ([5, 3, 1], 2) := by decide +kernel
theorem cell1_08 : at9 1 ([5, 2, 1, 1], 3) = ([2, 2, 2, 2, 1], 3) := by decide +kernel
theorem cell1_09 : at9 1 ([5, 2, 1, 1], 4) = ([3, 2, 1, 1, 1, 1], 1) := by decide +kernel
#print axioms cell1_09
end OPAC.Port.Audit
