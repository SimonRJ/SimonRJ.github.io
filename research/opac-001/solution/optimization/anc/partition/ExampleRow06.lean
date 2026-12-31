import ExampleFour
namespace OPAC.Port.Audit
set_option maxRecDepth 20000
set_option maxHeartbeats 100000000
theorem cell1_00 : at9 1 ([8, 1], 0) = ([6, 1, 1, 1], 0) := by decide +kernel
theorem cell1_01 : at9 1 ([8, 1], 1) = ([3, 2, 1, 1, 1, 1], 0) := by decide +kernel
theorem cell1_02 : at9 1 ([8, 1], 2) = ([1, 1, 1, 1, 1, 1, 1, 1, 1], 2) := by decide +kernel
theorem cell1_03 : at9 1 ([8, 1], 3) = ([5, 2, 2], 0) := by decide +kernel
theorem cell1_04 : at9 1 ([8, 1], 4) = ([5, 2, 2], 1) := by decide +kernel
#print axioms cell1_04
end OPAC.Port.Audit
