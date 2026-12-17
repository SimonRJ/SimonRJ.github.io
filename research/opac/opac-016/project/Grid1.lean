import Grid
namespace Grid
open TailData
set_option maxHeartbeats 4500000
set_option maxRecDepth 4000
theorem item7 : test table[7] = true := by decide +kernel
theorem item8 : test table[8] = true := by decide +kernel
theorem item9 : test table[9] = true := by decide +kernel
theorem item10 : test table[10] = true := by decide +kernel
theorem item11 : test table[11] = true := by decide +kernel
theorem item12 : test table[12] = true := by decide +kernel
theorem item13 : test table[13] = true := by decide +kernel
end Grid
