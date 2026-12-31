import ExampleFour
namespace OPAC.Port.Audit
set_option maxRecDepth 20000
set_option maxHeartbeats 100000000
theorem cell0_15 : at9 0 ([4, 2, 2, 1], 0) = ([3, 1, 1, 1, 1, 1, 1], 1) := by decide +kernel
theorem cell0_16 : at9 0 ([4, 2, 2, 1], 1) = ([2, 2, 2, 1, 1, 1], 3) := by decide +kernel
theorem cell0_17 : at9 0 ([4, 2, 2, 1], 2) = ([2, 2, 2, 1, 1, 1], 1) := by decide +kernel
theorem cell0_18 : at9 0 ([4, 2, 2, 1], 3) = ([2, 2, 2, 1, 1, 1], 2) := by decide +kernel
theorem cell0_19 : at9 0 ([4, 2, 2, 1], 4) = ([2, 2, 2, 1, 1, 1], 4) := by decide +kernel
#print axioms cell0_19
end OPAC.Port.Audit
