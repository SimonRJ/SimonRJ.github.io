import Grid
namespace Grid
open TailData
set_option maxHeartbeats 4500000
set_option maxRecDepth 4000
theorem item42 : test table[42] = true := by decide +kernel
theorem item43 : test table[43] = true := by decide +kernel
theorem item44 : test table[44] = true := by decide +kernel
theorem item45 : test table[45] = true := by decide +kernel
theorem item46 : test table[46] = true := by decide +kernel
theorem item47 : test table[47] = true := by decide +kernel
theorem item48 : test table[48] = true := by decide +kernel
end Grid
