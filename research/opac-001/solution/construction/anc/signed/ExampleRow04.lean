import ExampleFour
namespace OPAC.Port.Audit
set_option maxRecDepth 20000
set_option maxHeartbeats 100000000
theorem cell0_20 : at9 0 ([3, 3, 3], 0) = ([4, 3, 2], 3) := by decide +kernel
theorem cell0_21 : at9 0 ([3, 3, 3], 1) = ([8, 1], 3) := by decide +kernel
theorem cell0_22 : at9 0 ([3, 3, 3], 2) = ([4, 4, 1], 0) := by decide +kernel
theorem cell0_23 : at9 0 ([3, 3, 3], 3) = ([5, 2, 1, 1], 4) := by decide +kernel
theorem cell0_24 : at9 0 ([3, 3, 3], 4) = ([4, 3, 2], 4) := by decide +kernel
#print axioms cell0_24
end OPAC.Port.Audit
