import ExampleFour
namespace OPAC.Port.Audit
set_option maxRecDepth 20000
set_option maxHeartbeats 100000000
theorem cell0_10 : at9 0 ([4, 3, 1, 1], 0) = ([4, 3, 2], 1) := by decide +kernel
theorem cell0_11 : at9 0 ([4, 3, 1, 1], 1) = ([4, 4, 1], 2) := by decide +kernel
theorem cell0_12 : at9 0 ([4, 3, 1, 1], 2) = ([4, 3, 2], 0) := by decide +kernel
theorem cell0_13 : at9 0 ([4, 3, 1, 1], 3) = ([4, 4, 1], 4) := by decide +kernel
theorem cell0_14 : at9 0 ([4, 3, 1, 1], 4) = ([4, 4, 1], 1) := by decide +kernel
#print axioms cell0_14
end OPAC.Port.Audit
