import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Other02.PolyLemmas

/-!
# Sixteen values determine the polynomial
-/

open Finset

namespace Miura8

set_option maxHeartbeats 8000000 in
/-- A symmetric polynomial of total degree at most `6` is determined by its values at these sixteen
points. -/
lemma sixteen (c : ℕ → ℕ → ℚ) (hs : ∀ i j, i < 7 → j < 7 → c i j = c j i)
    (hl : ∀ i j, i < 7 → j < 7 → 6 < i + j → c i j = 0)
    (h0 : ev6 c 7 7 = 0)
    (h1 : ev6 c 8 7 = 0)
    (h2 : ev6 c 9 7 = 0)
    (h3 : ev6 c 10 7 = 0)
    (h4 : ev6 c 11 7 = 0)
    (h5 : ev6 c 12 7 = 0)
    (h6 : ev6 c 13 7 = 0)
    (h7 : ev6 c 8 8 = 0)
    (h8 : ev6 c 9 8 = 0)
    (h9 : ev6 c 10 8 = 0)
    (h10 : ev6 c 11 8 = 0)
    (h11 : ev6 c 12 8 = 0)
    (h12 : ev6 c 9 9 = 0)
    (h13 : ev6 c 10 9 = 0)
    (h14 : ev6 c 11 9 = 0)
    (h15 : ev6 c 10 10 = 0) :
    ∀ i j, i < 7 → j < 7 → c i j = 0 := by
  have s10 := hs 1 0 (by norm_num) (by norm_num)
  have z16 := hl 1 6 (by norm_num) (by norm_num) (by norm_num)
  have s20 := hs 2 0 (by norm_num) (by norm_num)
  have s21 := hs 2 1 (by norm_num) (by norm_num)
  have z25 := hl 2 5 (by norm_num) (by norm_num) (by norm_num)
  have z26 := hl 2 6 (by norm_num) (by norm_num) (by norm_num)
  have s30 := hs 3 0 (by norm_num) (by norm_num)
  have s31 := hs 3 1 (by norm_num) (by norm_num)
  have s32 := hs 3 2 (by norm_num) (by norm_num)
  have z34 := hl 3 4 (by norm_num) (by norm_num) (by norm_num)
  have z35 := hl 3 5 (by norm_num) (by norm_num) (by norm_num)
  have z36 := hl 3 6 (by norm_num) (by norm_num) (by norm_num)
  have s40 := hs 4 0 (by norm_num) (by norm_num)
  have s41 := hs 4 1 (by norm_num) (by norm_num)
  have s42 := hs 4 2 (by norm_num) (by norm_num)
  have z43 := hl 4 3 (by norm_num) (by norm_num) (by norm_num)
  have z44 := hl 4 4 (by norm_num) (by norm_num) (by norm_num)
  have z45 := hl 4 5 (by norm_num) (by norm_num) (by norm_num)
  have z46 := hl 4 6 (by norm_num) (by norm_num) (by norm_num)
  have s50 := hs 5 0 (by norm_num) (by norm_num)
  have s51 := hs 5 1 (by norm_num) (by norm_num)
  have z52 := hl 5 2 (by norm_num) (by norm_num) (by norm_num)
  have z53 := hl 5 3 (by norm_num) (by norm_num) (by norm_num)
  have z54 := hl 5 4 (by norm_num) (by norm_num) (by norm_num)
  have z55 := hl 5 5 (by norm_num) (by norm_num) (by norm_num)
  have z56 := hl 5 6 (by norm_num) (by norm_num) (by norm_num)
  have s60 := hs 6 0 (by norm_num) (by norm_num)
  have z61 := hl 6 1 (by norm_num) (by norm_num) (by norm_num)
  have z62 := hl 6 2 (by norm_num) (by norm_num) (by norm_num)
  have z63 := hl 6 3 (by norm_num) (by norm_num) (by norm_num)
  have z64 := hl 6 4 (by norm_num) (by norm_num) (by norm_num)
  have z65 := hl 6 5 (by norm_num) (by norm_num) (by norm_num)
  have z66 := hl 6 6 (by norm_num) (by norm_num) (by norm_num)
  simp only [ev6, sum_range_succ, sum_range_zero, z16, z25, z26, z34, z35, z36, z43, z44, z45,
    z46, z52, z53, z54, z55, z56, z61, z62, z63, z64, z65, z66, s10, s20, s21, s30, s31, s32, s40,
    s41, s42, s50, s51, s60] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  norm_num only at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  have e00 : c 0 0 = 0 := by
    linear_combination (38760) * h0 + (-217056) * h1 + (271320) * h2 + (-191520) * h3 + (79800) *
      h4 + (-18480) * h5 + (1848) * h6 + (237405) * h7 + (-446880) * h8 + (223440) * h9 + (-58800)
      * h10 + (6468) * h11 + (148960) * h12 + (-94080) * h13 + (11760) * h14 + (7056) * h15
  have e01 : c 0 1 = 0 := by
    linear_combination (-80507 / 6) * h0 + (1142602 / 15) * h1 + (-571301 / 6) * h2 + (66586) * h3
      + (-163805 / 6) * h4 + (18569 / 3) * h5 + (-18107 / 30) * h6 + (-1025213 / 12) * h7 +
      (487382 / 3) * h8 + (-243691 / 3) * h9 + (63665 / 3) * h10 + (-138299 / 60) * h11 + (-55188)
      * h12 + (105392 / 3) * h13 + (-13174 / 3) * h14 + (-2674) * h15
  have e02 : c 0 2 = 0 := by
    linear_combination (695387 / 360) * h0 + (-333181 / 30) * h1 + (362251 / 24) * h2 + (-214139 /
      18) * h3 + (134003 / 24) * h4 + (-87347 / 60) * h5 + (58727 / 360) * h6 + (92379 / 8) * h7 +
      (-133385 / 6) * h8 + (47565 / 4) * h9 + (-13713 / 4) * h10 + (3339 / 8) * h11 + (7147) * h12
      + (-13804 / 3) * h13 + (3647 / 6) * h14 + (336) * h15
  have e03 : c 0 3 = 0 := by
    linear_combination (-7105 / 48) * h0 + (5167 / 6) * h1 + (-21429 / 16) * h2 + (4967 / 4) * h3
      + (-32143 / 48) * h4 + (4651 / 24) * h5 + (-1121 / 48) * h6 + (-17983 / 24) * h7 + (5845 /
      4) * h8 + (-11053 / 12) * h9 + (7777 / 24) * h10 + (-1127 / 24) * h11 + (-378) * h12 + (742
      / 3) * h13 + (-119 / 3) * h14 + (-14) * h15
  have e04 : c 0 4 = 0 := by
    linear_combination (917 / 144) * h0 + (-899 / 24) * h1 + (1091 / 16) * h2 + (-2641 / 36) * h3
      + (2137 / 48) * h4 + (-341 / 24) * h5 + (269 / 144) * h6 + (189 / 8) * h7 + (-140 / 3) * h8
      + (147 / 4) * h9 + (-63 / 4) * h10 + (21 / 8) * h11 + (7) * h12 + (-14 / 3) * h13 + (7 / 6)
      * h14
  have e05 : c 0 5 = 0 := by
    linear_combination (-7 / 48) * h0 + (13 / 15) * h1 + (-89 / 48) * h2 + (9 / 4) * h3 + (-73 /
      48) * h4 + (13 / 24) * h5 + (-19 / 240) * h6 + (-7 / 24) * h7 + (7 / 12) * h8 + (-7 / 12) *
      h9 + (7 / 24) * h10 + (-7 / 120) * h11
  have e06 : c 0 6 = 0 := by
    linear_combination (1 / 720) * h0 + (-1 / 120) * h1 + (1 / 48) * h2 + (-1 / 36) * h3 + (1 /
      48) * h4 + (-1 / 120) * h5 + (1 / 720) * h6
  have e11 : c 1 1 = 0 := by
    linear_combination (695387 / 180) * h0 + (-333181 / 15) * h1 + (304111 / 12) * h2 + (-132059 /
      9) * h3 + (17371 / 4) * h4 + (-15797 / 30) * h5 + (111759 / 4) * h7 + (-160745 / 3) * h8 +
      (151435 / 6) * h9 + (-11703 / 2) * h10 + (15797 / 30) * h11 + (39323 / 2) * h12 + (-37778 /
      3) * h13 + (6035 / 4) * h14 + (36481 / 36) * h15
  have e12 : c 1 2 = 0 := by
    linear_combination (-7105 / 16) * h0 + (5167 / 2) * h1 + (-142393 / 48) * h2 + (20551 / 12) *
      h3 + (-8017 / 16) * h4 + (477 / 8) * h5 + (-79183 / 24) * h7 + (76757 / 12) * h8 + (-12031 /
      4) * h9 + (16465 / 24) * h10 + (-477 / 8) * h11 + (-19179 / 8) * h12 + (9299 / 6) * h13 +
      (-8879 / 48) * h14 + (-382 / 3) * h15
  have e13 : c 1 3 = 0 := by
    linear_combination (917 / 36) * h0 + (-899 / 6) * h1 + (4495 / 24) * h2 + (-2291 / 18) * h3 +
      (547 / 12) * h4 + (-161 / 24) * h5 + (4319 / 24) * h7 + (-2117 / 6) * h8 + (769 / 4) * h9 +
      (-1349 / 24) * h10 + (161 / 24) * h11 + (461 / 4) * h12 + (-907 / 12) * h13 + (85 / 8) * h14
      + (191 / 36) * h15
  have e14 : c 1 4 = 0 := by
    linear_combination (-35 / 48) * h0 + (13 / 3) * h1 + (-99 / 16) * h2 + (31 / 6) * h3 + (-107 /
      48) * h4 + (3 / 8) * h5 + (-109 / 24) * h7 + (9) * h8 + (-77 / 12) * h9 + (61 / 24) * h10 +
      (-3 / 8) * h11 + (-15 / 8) * h12 + (5 / 4) * h13 + (-5 / 16) * h14
  have e15 : c 1 5 = 0 := by
    linear_combination (1 / 120) * h0 + (-1 / 20) * h1 + (1 / 12) * h2 + (-1 / 12) * h3 + (1 / 24)
      * h4 + (-1 / 120) * h5 + (1 / 24) * h7 + (-1 / 12) * h8 + (1 / 12) * h9 + (-1 / 24) * h10 +
      (1 / 120) * h11
  have e22 : c 2 2 = 0 := by
    linear_combination (917 / 24) * h0 + (-899 / 4) * h1 + (5717 / 24) * h2 + (-647 / 6) * h3 +
      (431 / 24) * h4 + (938 / 3) * h7 + (-1837 / 3) * h8 + (743 / 3) * h9 + (-431 / 12) * h10 +
      (264) * h12 + (-1031 / 6) * h13 + (431 / 24) * h14 + (16) * h15
  have e23 : c 2 3 = 0 := by
    linear_combination (-35 / 24) * h0 + (26 / 3) * h1 + (-223 / 24) * h2 + (17 / 4) * h3 + (-17 /
      24) * h4 + (-73 / 6) * h7 + (289 / 12) * h8 + (-59 / 6) * h9 + (17 / 12) * h10 + (-21 / 2) *
      h12 + (83 / 12) * h13 + (-17 / 24) * h14 + (-2 / 3) * h15
  have e24 : c 2 4 = 0 := by
    linear_combination (1 / 48) * h0 + (-1 / 8) * h1 + (7 / 48) * h2 + (-1 / 12) * h3 + (1 / 48) *
      h4 + (1 / 6) * h7 + (-1 / 3) * h8 + (1 / 6) * h9 + (-1 / 24) * h10 + (1 / 8) * h12 + (-1 /
      12) * h13 + (1 / 48) * h14
  have e33 : c 3 3 = 0 := by
    linear_combination (1 / 36) * h0 + (-1 / 6) * h1 + (1 / 6) * h2 + (-1 / 18) * h3 + (1 / 4) *
      h7 + (-1 / 2) * h8 + (1 / 6) * h9 + (1 / 4) * h12 + (-1 / 6) * h13 + (1 / 36) * h15
  intro i j hi hj
  interval_cases i <;> interval_cases j <;>
    first
    | assumption
    | exact s10.trans e01
    | exact s20.trans e02
    | exact s21.trans e12
    | exact s30.trans e03
    | exact s31.trans e13
    | exact s32.trans e23
    | exact s40.trans e04
    | exact s41.trans e14
    | exact s42.trans e24
    | exact s50.trans e05
    | exact s51.trans e15
    | exact s60.trans e06

end Miura8
