import ExampleFour
namespace OPAC.Port.Audit
set_option maxRecDepth 20000
set_option maxHeartbeats 100000000
theorem cell1_20 : at9 1 ([3, 1, 1, 1, 1, 1, 1], 0) = ([6, 1, 1, 1], 2) := by decide +kernel
theorem cell1_21 : at9 1 ([3, 1, 1, 1, 1, 1, 1], 1) = ([1, 1, 1, 1, 1, 1, 1, 1, 1], 3) := by decide +kernel
theorem cell1_22 : at9 1 ([3, 1, 1, 1, 1, 1, 1], 2) = ([1, 1, 1, 1, 1, 1, 1, 1, 1], 0) := by decide +kernel
theorem cell1_23 : at9 1 ([3, 1, 1, 1, 1, 1, 1], 3) = ([6, 1, 1, 1], 4) := by decide +kernel
theorem cell1_24 : at9 1 ([3, 1, 1, 1, 1, 1, 1], 4) = ([1, 1, 1, 1, 1, 1, 1, 1, 1], 4) := by decide +kernel
#print axioms cell1_24
end OPAC.Port.Audit
