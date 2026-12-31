import ExampleFour
namespace OPAC.Port.Audit
set_option maxRecDepth 20000
set_option maxHeartbeats 100000000
theorem cell0_25 : at9 0 ([2, 2, 1, 1, 1, 1, 1], 0) = ([3, 1, 1, 1, 1, 1, 1], 2) := by decide +kernel
theorem cell0_26 : at9 0 ([2, 2, 1, 1, 1, 1, 1], 1) = ([4, 4, 1], 3) := by decide +kernel
theorem cell0_27 : at9 0 ([2, 2, 1, 1, 1, 1, 1], 2) = ([3, 1, 1, 1, 1, 1, 1], 4) := by decide +kernel
theorem cell0_28 : at9 0 ([2, 2, 1, 1, 1, 1, 1], 3) = ([8, 1], 1) := by decide +kernel
theorem cell0_29 : at9 0 ([2, 2, 1, 1, 1, 1, 1], 4) = ([3, 1, 1, 1, 1, 1, 1], 0) := by decide +kernel
#print axioms cell0_29
end OPAC.Port.Audit
