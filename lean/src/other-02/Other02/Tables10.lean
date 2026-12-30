import Other02.Tables9

/-!
# The count for the 10 by 10 grid

`v{n}_{L}` is the number of height functions with `L + 2` rows, `n + 1` columns and exactly eight
strict extrema.  Every step is evaluated by the kernel; no compiled code is trusted.
-/

set_option maxRecDepth 100000

namespace Miura8.DP

dp_tables 9 8

theorem g9_0 : Good 8 0 t9_0 := good_zero t9_0_ok
theorem g9_1 : Good 8 1 t9_1 := good_next g9_0 t9_1_ok
theorem g9_2 : Good 8 2 t9_2 := good_next g9_1 t9_2_ok
theorem g9_3 : Good 8 3 t9_3 := good_next g9_2 t9_3_ok
theorem g9_4 : Good 8 4 t9_4 := good_next g9_3 t9_4_ok
theorem g9_5 : Good 8 5 t9_5 := good_next g9_4 t9_5_ok
theorem g9_6 : Good 8 6 t9_6 := good_next g9_5 t9_6_ok
theorem g9_7 : Good 8 7 t9_7 := good_next g9_6 t9_7_ok
theorem g9_8 : Good 8 8 t9_8 := good_next g9_7 t9_8_ok

theorem v9_8 : total 8 9 (dd 8) = 2079684 :=
  (E8_of_good 8 8 _ g9_8).symm.trans (by decide +kernel)

end Miura8.DP
