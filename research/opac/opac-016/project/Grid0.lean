import Grid
namespace Grid
open TailData
set_option maxHeartbeats 4500000
set_option maxRecDepth 4000
theorem item0 : test table[0] = true := by decide +kernel
theorem item1 : test table[1] = true := by decide +kernel
theorem item2 : test table[2] = true := by decide +kernel
theorem item3 : test table[3] = true := by decide +kernel
theorem item4 : test table[4] = true := by decide +kernel
theorem item5 : test table[5] = true := by decide +kernel
theorem item6 : test table[6] = true := by decide +kernel
end Grid
