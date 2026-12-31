import ExampleFour
namespace OPAC.Port.Audit
set_option maxRecDepth 20000
set_option maxHeartbeats 100000000
theorem cell1_10 : at9 1 ([4, 4, 1], 0) = ([3, 2, 1, 1, 1, 1], 2) := by decide +kernel
theorem cell1_11 : at9 1 ([4, 4, 1], 1) = ([6, 1, 1, 1], 1) := by decide +kernel
theorem cell1_12 : at9 1 ([4, 4, 1], 2) = ([3, 2, 1, 1, 1, 1], 4) := by decide +kernel
theorem cell1_13 : at9 1 ([4, 4, 1], 3) = ([1, 1, 1, 1, 1, 1, 1, 1, 1], 1) := by decide +kernel
theorem cell1_14 : at9 1 ([4, 4, 1], 4) = ([2, 2, 2, 2, 1], 1) := by decide +kernel
#print axioms cell1_14
end OPAC.Port.Audit
