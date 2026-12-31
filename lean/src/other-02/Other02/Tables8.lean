import Other02.Tables7

/-!
# Counts for width 8

`v{n}_{L}` is the number of height functions with `L + 2` rows, `n + 1` columns and exactly eight
strict extrema.  Every step is evaluated by the kernel; no compiled code is trusted.
-/

set_option maxRecDepth 100000

namespace Miura8.DP

dp_tables 7 10

theorem g7_0 : Good 6 0 t7_0 := good_zero t7_0_ok
theorem g7_1 : Good 6 1 t7_1 := good_next g7_0 t7_1_ok
theorem g7_2 : Good 6 2 t7_2 := good_next g7_1 t7_2_ok
theorem g7_3 : Good 6 3 t7_3 := good_next g7_2 t7_3_ok
theorem g7_4 : Good 6 4 t7_4 := good_next g7_3 t7_4_ok
theorem g7_5 : Good 6 5 t7_5 := good_next g7_4 t7_5_ok
theorem g7_6 : Good 6 6 t7_6 := good_next g7_5 t7_6_ok
theorem g7_7 : Good 6 7 t7_7 := good_next g7_6 t7_7_ok
theorem g7_8 : Good 6 8 t7_8 := good_next g7_7 t7_8_ok
theorem g7_9 : Good 6 9 t7_9 := good_next g7_8 t7_9_ok
theorem g7_10 : Good 6 10 t7_10 := good_next g7_9 t7_10_ok

theorem v7_6 : total 6 7 (dd 8) = 540028 :=
  (E8_of_good 6 6 _ g7_6).symm.trans (by decide +kernel)
theorem v7_7 : total 7 7 (dd 8) = 788332 :=
  (E8_of_good 6 7 _ g7_7).symm.trans (by decide +kernel)
theorem v7_8 : total 8 7 (dd 8) = 1101364 :=
  (E8_of_good 6 8 _ g7_8).symm.trans (by decide +kernel)
theorem v7_9 : total 9 7 (dd 8) = 1488232 :=
  (E8_of_good 6 9 _ g7_9).symm.trans (by decide +kernel)
theorem v7_10 : total 10 7 (dd 8) = 1958864 :=
  (E8_of_good 6 10 _ g7_10).symm.trans (by decide +kernel)

end Miura8.DP
