import Other02.Oracle

/-!
# Counts for widths 2 to 6

`v{n}_{L}` is the number of height functions with `L + 2` rows, `n + 1` columns and exactly eight
strict extrema.  Every step is evaluated by the kernel; no compiled code is trusted.
-/

set_option maxRecDepth 100000

namespace Miura8.DP

dp_tables 1 11

theorem g1_0 : Good 0 0 t1_0 := good_zero t1_0_ok
theorem g1_1 : Good 0 1 t1_1 := good_next g1_0 t1_1_ok
theorem g1_2 : Good 0 2 t1_2 := good_next g1_1 t1_2_ok
theorem g1_3 : Good 0 3 t1_3 := good_next g1_2 t1_3_ok
theorem g1_4 : Good 0 4 t1_4 := good_next g1_3 t1_4_ok
theorem g1_5 : Good 0 5 t1_5 := good_next g1_4 t1_5_ok
theorem g1_6 : Good 0 6 t1_6 := good_next g1_5 t1_6_ok
theorem g1_7 : Good 0 7 t1_7 := good_next g1_6 t1_7_ok
theorem g1_8 : Good 0 8 t1_8 := good_next g1_7 t1_8_ok
theorem g1_9 : Good 0 9 t1_9 := good_next g1_8 t1_9_ok
theorem g1_10 : Good 0 10 t1_10 := good_next g1_9 t1_10_ok
theorem g1_11 : Good 0 11 t1_11 := good_next g1_10 t1_11_ok

theorem v1_5 : total 5 1 (dd 8) = 292 :=
  (E8_of_good 0 5 _ g1_5).symm.trans (by decide +kernel)
theorem v1_6 : total 6 1 (dd 8) = 924 :=
  (E8_of_good 0 6 _ g1_6).symm.trans (by decide +kernel)
theorem v1_7 : total 7 1 (dd 8) = 2428 :=
  (E8_of_good 0 7 _ g1_7).symm.trans (by decide +kernel)
theorem v1_8 : total 8 1 (dd 8) = 5508 :=
  (E8_of_good 0 8 _ g1_8).symm.trans (by decide +kernel)
theorem v1_9 : total 9 1 (dd 8) = 11172 :=
  (E8_of_good 0 9 _ g1_9).symm.trans (by decide +kernel)
theorem v1_10 : total 10 1 (dd 8) = 20792 :=
  (E8_of_good 0 10 _ g1_10).symm.trans (by decide +kernel)
theorem v1_11 : total 11 1 (dd 8) = 36168 :=
  (E8_of_good 0 11 _ g1_11).symm.trans (by decide +kernel)

dp_tables 2 11

theorem g2_0 : Good 1 0 t2_0 := good_zero t2_0_ok
theorem g2_1 : Good 1 1 t2_1 := good_next g2_0 t2_1_ok
theorem g2_2 : Good 1 2 t2_2 := good_next g2_1 t2_2_ok
theorem g2_3 : Good 1 3 t2_3 := good_next g2_2 t2_3_ok
theorem g2_4 : Good 1 4 t2_4 := good_next g2_3 t2_4_ok
theorem g2_5 : Good 1 5 t2_5 := good_next g2_4 t2_5_ok
theorem g2_6 : Good 1 6 t2_6 := good_next g2_5 t2_6_ok
theorem g2_7 : Good 1 7 t2_7 := good_next g2_6 t2_7_ok
theorem g2_8 : Good 1 8 t2_8 := good_next g2_7 t2_8_ok
theorem g2_9 : Good 1 9 t2_9 := good_next g2_8 t2_9_ok
theorem g2_10 : Good 1 10 t2_10 := good_next g2_9 t2_10_ok
theorem g2_11 : Good 1 11 t2_11 := good_next g2_10 t2_11_ok

theorem v2_5 : total 5 2 (dd 8) = 4548 :=
  (E8_of_good 1 5 _ g2_5).symm.trans (by decide +kernel)
theorem v2_6 : total 6 2 (dd 8) = 10676 :=
  (E8_of_good 1 6 _ g2_6).symm.trans (by decide +kernel)
theorem v2_7 : total 7 2 (dd 8) = 21714 :=
  (E8_of_good 1 7 _ g2_7).symm.trans (by decide +kernel)
theorem v2_8 : total 8 2 (dd 8) = 39930 :=
  (E8_of_good 1 8 _ g2_8).symm.trans (by decide +kernel)
theorem v2_9 : total 9 2 (dd 8) = 68112 :=
  (E8_of_good 1 9 _ g2_9).symm.trans (by decide +kernel)
theorem v2_10 : total 10 2 (dd 8) = 109604 :=
  (E8_of_good 1 10 _ g2_10).symm.trans (by decide +kernel)
theorem v2_11 : total 11 2 (dd 8) = 168346 :=
  (E8_of_good 1 11 _ g2_11).symm.trans (by decide +kernel)

dp_tables 3 11

theorem g3_0 : Good 2 0 t3_0 := good_zero t3_0_ok
theorem g3_1 : Good 2 1 t3_1 := good_next g3_0 t3_1_ok
theorem g3_2 : Good 2 2 t3_2 := good_next g3_1 t3_2_ok
theorem g3_3 : Good 2 3 t3_3 := good_next g3_2 t3_3_ok
theorem g3_4 : Good 2 4 t3_4 := good_next g3_3 t3_4_ok
theorem g3_5 : Good 2 5 t3_5 := good_next g3_4 t3_5_ok
theorem g3_6 : Good 2 6 t3_6 := good_next g3_5 t3_6_ok
theorem g3_7 : Good 2 7 t3_7 := good_next g3_6 t3_7_ok
theorem g3_8 : Good 2 8 t3_8 := good_next g3_7 t3_8_ok
theorem g3_9 : Good 2 9 t3_9 := good_next g3_8 t3_9_ok
theorem g3_10 : Good 2 10 t3_10 := good_next g3_9 t3_10_ok
theorem g3_11 : Good 2 11 t3_11 := good_next g3_10 t3_11_ok

theorem v3_5 : total 5 3 (dd 8) = 20356 :=
  (E8_of_good 2 5 _ g3_5).symm.trans (by decide +kernel)
theorem v3_6 : total 6 3 (dd 8) = 41312 :=
  (E8_of_good 2 6 _ g3_6).symm.trans (by decide +kernel)
theorem v3_7 : total 7 3 (dd 8) = 74804 :=
  (E8_of_good 2 7 _ g3_7).symm.trans (by decide +kernel)
theorem v3_8 : total 8 3 (dd 8) = 124756 :=
  (E8_of_good 2 8 _ g3_8).symm.trans (by decide +kernel)
theorem v3_9 : total 9 3 (dd 8) = 195588 :=
  (E8_of_good 2 9 _ g3_9).symm.trans (by decide +kernel)
theorem v3_10 : total 10 3 (dd 8) = 292252 :=
  (E8_of_good 2 10 _ g3_10).symm.trans (by decide +kernel)
theorem v3_11 : total 11 3 (dd 8) = 420272 :=
  (E8_of_good 2 11 _ g3_11).symm.trans (by decide +kernel)

dp_tables 4 11

theorem g4_0 : Good 3 0 t4_0 := good_zero t4_0_ok
theorem g4_1 : Good 3 1 t4_1 := good_next g4_0 t4_1_ok
theorem g4_2 : Good 3 2 t4_2 := good_next g4_1 t4_2_ok
theorem g4_3 : Good 3 3 t4_3 := good_next g4_2 t4_3_ok
theorem g4_4 : Good 3 4 t4_4 := good_next g4_3 t4_4_ok
theorem g4_5 : Good 3 5 t4_5 := good_next g4_4 t4_5_ok
theorem g4_6 : Good 3 6 t4_6 := good_next g4_5 t4_6_ok
theorem g4_7 : Good 3 7 t4_7 := good_next g4_6 t4_7_ok
theorem g4_8 : Good 3 8 t4_8 := good_next g4_7 t4_8_ok
theorem g4_9 : Good 3 9 t4_9 := good_next g4_8 t4_9_ok
theorem g4_10 : Good 3 10 t4_10 := good_next g4_9 t4_10_ok
theorem g4_11 : Good 3 11 t4_11 := good_next g4_10 t4_11_ok

theorem v4_5 : total 5 4 (dd 8) = 56850 :=
  (E8_of_good 3 5 _ g4_5).symm.trans (by decide +kernel)
theorem v4_6 : total 6 4 (dd 8) = 104112 :=
  (E8_of_good 3 6 _ g4_6).symm.trans (by decide +kernel)
theorem v4_7 : total 7 4 (dd 8) = 173056 :=
  (E8_of_good 3 7 _ g4_7).symm.trans (by decide +kernel)
theorem v4_8 : total 8 4 (dd 8) = 268532 :=
  (E8_of_good 3 8 _ g4_8).symm.trans (by decide +kernel)
theorem v4_9 : total 9 4 (dd 8) = 395958 :=
  (E8_of_good 3 9 _ g4_9).symm.trans (by decide +kernel)
theorem v4_10 : total 10 4 (dd 8) = 561356 :=
  (E8_of_good 3 10 _ g4_10).symm.trans (by decide +kernel)
theorem v4_11 : total 11 4 (dd 8) = 771392 :=
  (E8_of_good 3 11 _ g4_11).symm.trans (by decide +kernel)

dp_tables 5 11

theorem g5_0 : Good 4 0 t5_0 := good_zero t5_0_ok
theorem g5_1 : Good 4 1 t5_1 := good_next g5_0 t5_1_ok
theorem g5_2 : Good 4 2 t5_2 := good_next g5_1 t5_2_ok
theorem g5_3 : Good 4 3 t5_3 := good_next g5_2 t5_3_ok
theorem g5_4 : Good 4 4 t5_4 := good_next g5_3 t5_4_ok
theorem g5_5 : Good 4 5 t5_5 := good_next g5_4 t5_5_ok
theorem g5_6 : Good 4 6 t5_6 := good_next g5_5 t5_6_ok
theorem g5_7 : Good 4 7 t5_7 := good_next g5_6 t5_7_ok
theorem g5_8 : Good 4 8 t5_8 := good_next g5_7 t5_8_ok
theorem g5_9 : Good 4 9 t5_9 := good_next g5_8 t5_9_ok
theorem g5_10 : Good 4 10 t5_10 := good_next g5_9 t5_10_ok
theorem g5_11 : Good 4 11 t5_11 := good_next g5_10 t5_11_ok

theorem v5_5 : total 5 5 (dd 8) = 120336 :=
  (E8_of_good 4 5 _ g5_5).symm.trans (by decide +kernel)
theorem v5_6 : total 6 5 (dd 8) = 204692 :=
  (E8_of_good 4 6 _ g5_6).symm.trans (by decide +kernel)
theorem v5_7 : total 7 5 (dd 8) = 320832 :=
  (E8_of_good 4 7 _ g5_7).symm.trans (by decide +kernel)
theorem v5_8 : total 8 5 (dd 8) = 474708 :=
  (E8_of_good 4 8 _ g5_8).symm.trans (by decide +kernel)
theorem v5_9 : total 9 5 (dd 8) = 672912 :=
  (E8_of_good 4 9 _ g5_9).symm.trans (by decide +kernel)
theorem v5_10 : total 10 5 (dd 8) = 922712 :=
  (E8_of_good 4 10 _ g5_10).symm.trans (by decide +kernel)
theorem v5_11 : total 11 5 (dd 8) = 1232092 :=
  (E8_of_good 4 11 _ g5_11).symm.trans (by decide +kernel)

end Miura8.DP
