import ExampleFour
namespace OPAC.Port.Audit
set_option maxRecDepth 20000
set_option maxHeartbeats 100000000
theorem cell0_05 : at9 0 ([5, 1, 1, 1, 1], 0) = ([2, 2, 2, 1, 1, 1], 0) := by decide +kernel
theorem cell0_06 : at9 0 ([5, 1, 1, 1, 1], 1) = ([3, 1, 1, 1, 1, 1, 1], 3) := by decide +kernel
theorem cell0_07 : at9 0 ([5, 1, 1, 1, 1], 2) = ([5, 2, 1, 1], 0) := by decide +kernel
theorem cell0_08 : at9 0 ([5, 1, 1, 1, 1], 3) = ([8, 1], 4) := by decide +kernel
theorem cell0_09 : at9 0 ([5, 1, 1, 1, 1], 4) = ([5, 2, 1, 1], 2) := by decide +kernel
#print axioms cell0_09
end OPAC.Port.Audit
