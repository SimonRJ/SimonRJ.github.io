import Other02.Oracle

/-!
# Counts for width 7

`v{n}_{L}` is the number of height functions with `L + 2` rows, `n + 1` columns and exactly eight
strict extrema.  Every step is evaluated by the kernel; no compiled code is trusted.
-/

set_option maxRecDepth 100000

namespace Miura8.DP

dp_tables 6 11

theorem g6_0 : Good 5 0 t6_0 := good_zero t6_0_ok
theorem g6_1 : Good 5 1 t6_1 := good_next g6_0 t6_1_ok
theorem g6_2 : Good 5 2 t6_2 := good_next g6_1 t6_2_ok
theorem g6_3 : Good 5 3 t6_3 := good_next g6_2 t6_3_ok
theorem g6_4 : Good 5 4 t6_4 := good_next g6_3 t6_4_ok
theorem g6_5 : Good 5 5 t6_5 := good_next g6_4 t6_5_ok
theorem g6_6 : Good 5 6 t6_6 := good_next g6_5 t6_6_ok
theorem g6_7 : Good 5 7 t6_7 := good_next g6_6 t6_7_ok
theorem g6_8 : Good 5 8 t6_8 := good_next g6_7 t6_8_ok
theorem g6_9 : Good 5 9 t6_9 := good_next g6_8 t6_9_ok
theorem g6_10 : Good 5 10 t6_10 := good_next g6_9 t6_10_ok
theorem g6_11 : Good 5 11 t6_11 := good_next g6_10 t6_11_ok

theorem v6_5 : total 5 6 (dd 8) = 215820 :=
  (E8_of_good 5 5 _ g6_5).symm.trans (by decide +kernel)
theorem v6_6 : total 6 6 (dd 8) = 348128 :=
  (E8_of_good 5 6 _ g6_6).symm.trans (by decide +kernel)
theorem v6_7 : total 7 6 (dd 8) = 523690 :=
  (E8_of_good 5 7 _ g6_7).symm.trans (by decide +kernel)
theorem v6_8 : total 8 6 (dd 8) = 749616 :=
  (E8_of_good 5 8 _ g6_8).symm.trans (by decide +kernel)
theorem v6_9 : total 9 6 (dd 8) = 1033728 :=
  (E8_of_good 5 9 _ g6_9).symm.trans (by decide +kernel)
theorem v6_10 : total 10 6 (dd 8) = 1384596 :=
  (E8_of_good 5 10 _ g6_10).symm.trans (by decide +kernel)
theorem v6_11 : total 11 6 (dd 8) = 1811578 :=
  (E8_of_good 5 11 _ g6_11).symm.trans (by decide +kernel)

end Miura8.DP
