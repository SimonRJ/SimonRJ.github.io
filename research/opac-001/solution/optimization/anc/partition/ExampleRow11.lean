import ExampleFour
namespace OPAC.Port.Audit
set_option maxRecDepth 20000
set_option maxHeartbeats 100000000
theorem cell1_25 : at9 1 ([2, 2, 2, 1, 1, 1], 0) = ([2, 2, 2, 2, 1], 2) := by decide +kernel
theorem cell1_26 : at9 1 ([2, 2, 2, 1, 1, 1], 1) = ([6, 1, 1, 1], 3) := by decide +kernel
theorem cell1_27 : at9 1 ([2, 2, 2, 1, 1, 1], 2) = ([2, 2, 2, 2, 1], 4) := by decide +kernel
theorem cell1_28 : at9 1 ([2, 2, 2, 1, 1, 1], 3) = ([5, 3, 1], 1) := by decide +kernel
theorem cell1_29 : at9 1 ([2, 2, 2, 1, 1, 1], 4) = ([5, 3, 1], 0) := by decide +kernel
#print axioms cell1_29
end OPAC.Port.Audit
