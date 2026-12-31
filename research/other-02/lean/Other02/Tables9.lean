import Other02.Tables8

/-!
# Counts for width 9

`v{n}_{L}` is the number of height functions with `L + 2` rows, `n + 1` columns and exactly eight
strict extrema.  Every step is evaluated by the kernel; no compiled code is trusted.
-/

set_option maxRecDepth 100000

namespace Miura8.DP

dp_tables 8 9

theorem g8_0 : Good 7 0 t8_0 := good_zero t8_0_ok
theorem g8_1 : Good 7 1 t8_1 := good_next g8_0 t8_1_ok
theorem g8_2 : Good 7 2 t8_2 := good_next g8_1 t8_2_ok
theorem g8_3 : Good 7 3 t8_3 := good_next g8_2 t8_3_ok
theorem g8_4 : Good 7 4 t8_4 := good_next g8_3 t8_4_ok
theorem g8_5 : Good 7 5 t8_5 := good_next g8_4 t8_5_ok
theorem g8_6 : Good 7 6 t8_6 := good_next g8_5 t8_6_ok
theorem g8_7 : Good 7 7 t8_7 := good_next g8_6 t8_7_ok
theorem g8_8 : Good 7 8 t8_8 := good_next g8_7 t8_8_ok
theorem g8_9 : Good 7 9 t8_9 := good_next g8_8 t8_9_ok

theorem v8_7 : total 7 8 (dd 8) = 1124264 :=
  (E8_of_good 7 7 _ g8_7).symm.trans (by decide +kernel)
theorem v8_8 : total 8 8 (dd 8) = 1541080 :=
  (E8_of_good 7 8 _ g8_8).symm.trans (by decide +kernel)
theorem v8_9 : total 9 8 (dd 8) = 2049230 :=
  (E8_of_good 7 9 _ g8_9).symm.trans (by decide +kernel)

end Miura8.DP
