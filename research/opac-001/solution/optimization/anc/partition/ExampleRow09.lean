import ExampleFour
namespace OPAC.Port.Audit
set_option maxRecDepth 20000
set_option maxHeartbeats 100000000
theorem cell1_15 : at9 1 ([4, 3, 2], 0) = ([5, 2, 2], 3) := by decide +kernel
theorem cell1_16 : at9 1 ([4, 3, 2], 1) = ([5, 2, 2], 2) := by decide +kernel
theorem cell1_17 : at9 1 ([4, 3, 2], 2) = ([2, 2, 2, 2, 1], 0) := by decide +kernel
theorem cell1_18 : at9 1 ([4, 3, 2], 3) = ([5, 2, 2], 4) := by decide +kernel
theorem cell1_19 : at9 1 ([4, 3, 2], 4) = ([5, 3, 1], 4) := by decide +kernel
#print axioms cell1_19
end OPAC.Port.Audit
