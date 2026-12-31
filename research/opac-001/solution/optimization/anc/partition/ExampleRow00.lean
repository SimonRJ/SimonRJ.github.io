import ExampleFour
namespace OPAC.Port.Audit
set_option maxRecDepth 20000
set_option maxHeartbeats 100000000
theorem cell0_00 : at9 0 ([7, 2], 0) = ([8, 1], 2) := by decide +kernel
theorem cell0_01 : at9 0 ([7, 2], 1) = ([5, 2, 1, 1], 3) := by decide +kernel
theorem cell0_02 : at9 0 ([7, 2], 2) = ([8, 1], 0) := by decide +kernel
theorem cell0_03 : at9 0 ([7, 2], 3) = ([4, 3, 2], 2) := by decide +kernel
theorem cell0_04 : at9 0 ([7, 2], 4) = ([5, 2, 1, 1], 1) := by decide +kernel
#print axioms cell0_04
end OPAC.Port.Audit
