import Other02.Inputs
import Other02.Sixteen
import Other02.TablesSmall
import Other02.Tables10

/-!
# The degree-eight theorem without premises

`guptaInputs` and `transferTables` prove the two premise structures of `Other02.Main`, so its
theorems hold unconditionally.  They are restated here without premises.
-/

open Finset

namespace Miura8

/-- Coefficients of total degree above `6` vanish under a bound of order `6`. -/
lemma bivariate_low_degree6 (c : ℕ → ℕ → ℚ) (B : ℚ) (T : ℕ)
    (hb : ∀ m n : ℕ, T ≤ m → T ≤ n → |ev6 c m n| ≤ B * ((m : ℚ) + n) ^ 6) :
    ∀ i j, i < 7 → j < 7 → 6 < i + j → c i j = 0 := by
  have hray : ∀ α : ℕ, 1 ≤ α → ∀ r, 6 < r → r ≤ 12 →
      ∑ i ∈ range 7, ∑ j ∈ range 7, (if i + j = r then c i j * (α : ℚ) ^ i else 0) = 0 := by
    intro α hα
    apply high_coeffs_zero 6 _ (B * ((α : ℚ) + 1) ^ 6) T 12
    intro t ht
    have h := hb (α * t) t (le_trans ht (Nat.le_mul_of_pos_left t hα)) ht
    push_cast at h
    rw [← ev6_ray]
    calc |ev6 c (α * t) t| ≤ B * ((α : ℚ) * t + t) ^ 6 := h
      _ = B * ((α : ℚ) + 1) ^ 6 * (t : ℚ) ^ 6 := by ring
  intro i j hi hj hij
  have hr := fun α hα => hray α hα (i + j) hij (by omega)
  have hpoly : ∀ x ∈ (range 7).image (fun k : ℕ => ((k + 1 : ℕ) : ℚ)),
      ∑ i' ∈ range 7, (∑ j' ∈ range 7, if i' + j' = i + j then c i' j' else 0) * x ^ i' = 0 := by
    intro x hx
    simp only [mem_image, mem_range] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    refine Eq.trans ?_ (hr (k + 1) (by omega))
    apply sum_congr rfl; intro i' _
    rw [sum_mul]; apply sum_congr rfl; intro j' _
    split_ifs <;> simp
  have hcard : 7 ≤ ((range 7).image (fun k : ℕ => ((k + 1 : ℕ) : ℚ))).card := by
    rw [card_image_of_injective _ (fun a b h => by simpa using h)]; simp
  have := coeffs_zero 7 _ _ hcard hpoly i hi
  rw [sum_eq_single j (fun j' _ hj' => by rw [if_neg (by omega)])
    (fun h' => absurd (mem_range.2 hj) h'), if_pos rfl] at this
  exact this

lemma E8_total (L k : ℕ) : E8 (L + 2) (k + 1) = total L k (dd 8) := Ecount_eq_total L k 8

/-- **Proposition 6.1, without premises.** On `m, n ≥ 7`, `E₈(m, n) = p̂₈(m, n)`. -/
theorem E8_formula (m n : ℕ) (hm : 7 ≤ m) (hn : 7 ≤ n) : (E8 m n : ℚ) = p8hat m n := by
  obtain ⟨c, hcs, hc⟩ := E8_symm_poly
  obtain ⟨C, hC⟩ := E8_growth6
  have hlow := bivariate_low_degree6 c C 7 fun m n hm hn => by
    rw [← hc m n hm hn, abs_of_nonneg (by positivity)]
    exact hC m n (by omega) (by omega)
  have key : ∀ (x y v : ℕ), 7 ≤ x → 7 ≤ y → E8 x y = v → (v : ℚ) = p8hat x y →
      ev6 (fun i j => c i j - p8c i j) x y = 0 := by
    intro x y v hx hy h1 h2
    rw [ev6_sub, ← hc x y hx hy, ev6_p8c, h1, h2, sub_self]
  have hp : ∀ i j, i < 7 → j < 7 → 6 < i + j → p8c i j = 0 := by
    intro i j hi hj h
    interval_cases i <;> interval_cases j <;> first | (exfalso; omega) | simp [p8c, p8L]
  have h := sixteen (fun i j => c i j - p8c i j)
    (fun i j hi hj => by simp only; rw [hcs i j hi hj, p8c_symm i j hi hj])
    (fun i j hi hj h => by simp only; rw [hlow i j hi hj h, hp i j hi hj h, sub_zero])
    (by exact_mod_cast key 7 7 _ (by norm_num) (by norm_num) ((E8_total 5 6).trans DP.v6_5) (by norm_num [p8hat]))
    (by exact_mod_cast key 8 7 _ (by norm_num) (by norm_num) ((E8_total 6 6).trans DP.v6_6) (by norm_num [p8hat]))
    (by exact_mod_cast key 9 7 _ (by norm_num) (by norm_num) ((E8_total 7 6).trans DP.v6_7) (by norm_num [p8hat]))
    (by exact_mod_cast key 10 7 _ (by norm_num) (by norm_num) ((E8_total 8 6).trans DP.v6_8) (by norm_num [p8hat]))
    (by exact_mod_cast key 11 7 _ (by norm_num) (by norm_num) ((E8_total 9 6).trans DP.v6_9) (by norm_num [p8hat]))
    (by exact_mod_cast key 12 7 _ (by norm_num) (by norm_num) ((E8_total 10 6).trans DP.v6_10) (by norm_num [p8hat]))
    (by exact_mod_cast key 13 7 _ (by norm_num) (by norm_num) ((E8_total 11 6).trans DP.v6_11) (by norm_num [p8hat]))
    (by exact_mod_cast key 8 8 _ (by norm_num) (by norm_num) ((E8_total 6 7).trans DP.v7_6) (by norm_num [p8hat]))
    (by exact_mod_cast key 9 8 _ (by norm_num) (by norm_num) ((E8_total 7 7).trans DP.v7_7) (by norm_num [p8hat]))
    (by exact_mod_cast key 10 8 _ (by norm_num) (by norm_num) ((E8_total 8 7).trans DP.v7_8) (by norm_num [p8hat]))
    (by exact_mod_cast key 11 8 _ (by norm_num) (by norm_num) ((E8_total 9 7).trans DP.v7_9) (by norm_num [p8hat]))
    (by exact_mod_cast key 12 8 _ (by norm_num) (by norm_num) ((E8_total 10 7).trans DP.v7_10) (by norm_num [p8hat]))
    (by exact_mod_cast key 9 9 _ (by norm_num) (by norm_num) ((E8_total 7 8).trans DP.v8_7) (by norm_num [p8hat]))
    (by exact_mod_cast key 10 9 _ (by norm_num) (by norm_num) ((E8_total 8 8).trans DP.v8_8) (by norm_num [p8hat]))
    (by exact_mod_cast key 11 9 _ (by norm_num) (by norm_num) ((E8_total 9 8).trans DP.v8_9) (by norm_num [p8hat]))
    (by exact_mod_cast key 10 10 _ (by norm_num) (by norm_num) ((E8_total 8 9).trans DP.v9_8) (by norm_num [p8hat]))
  rw [hc m n hm hn, ← ev6_p8c]
  exact ev6_congr (fun i j hi hj => by have := h i j hi hj; simp only at this; linarith) _ _

/-- **All six inputs quoted by the paper are proved.** -/
theorem guptaInputs : GuptaInputs where
  P8_exists := E8_symm_poly
  E8_growth := by
    obtain ⟨C, hC⟩ := E8_growth6
    refine ⟨|C|, fun m n hm hn => (hC m n (by omega) (by omega)).trans ?_⟩
    have h1 : (1 : ℚ) ≤ (m : ℚ) + n := by
      have : (7 : ℚ) ≤ m := by exact_mod_cast hm
      have : (0 : ℚ) ≤ n := Nat.cast_nonneg n
      linarith
    exact mul_le_mul (le_abs_self C) (pow_le_pow_right₀ h1 (by norm_num)) (by positivity) (abs_nonneg C)
  R_nonneg a b m n hab _ _ hm hn := R_nonneg_all a b m n hab hm hn
  N_high a b hab _ _ := Nsplit_high a b hab
  N_row a b m hab _ _ hm := Nsplit_row a b m hab (by omega)
  N_col a b n hab _ _ hn := Nsplit_col a b n hab (by omega)

/-- **Both tables of counts are proved.** -/
theorem transferTables : TransferTables where
  table1_eq m n hm1 hm2 hn1 hn2 := by
    have h := (E8_formula m n hm1 hn1).trans (table1_eq_p8hat m n hm1 hm2 hn1 hn2).symm
    exact_mod_cast h
  table2_eq m n hm1 hm2 hn1 hn2 := by
    have key : ∀ (L k v : ℕ), total L k (dd 8) = v → E8 (k + 1) (L + 2) = v := by
      intro L k v h
      rw [← h, ← E8_total]; exact Ecount_comm 8
    unfold A8
    interval_cases m <;> interval_cases n
    · rw [key 5 1 _ DP.v1_5]; decide
    · rw [key 6 1 _ DP.v1_6]; decide
    · rw [key 7 1 _ DP.v1_7]; decide
    · rw [key 8 1 _ DP.v1_8]; decide
    · rw [key 9 1 _ DP.v1_9]; decide
    · rw [key 10 1 _ DP.v1_10]; decide
    · rw [key 11 1 _ DP.v1_11]; decide
    · rw [key 5 2 _ DP.v2_5]; decide
    · rw [key 6 2 _ DP.v2_6]; decide
    · rw [key 7 2 _ DP.v2_7]; decide
    · rw [key 8 2 _ DP.v2_8]; decide
    · rw [key 9 2 _ DP.v2_9]; decide
    · rw [key 10 2 _ DP.v2_10]; decide
    · rw [key 11 2 _ DP.v2_11]; decide
    · rw [key 5 3 _ DP.v3_5]; decide
    · rw [key 6 3 _ DP.v3_6]; decide
    · rw [key 7 3 _ DP.v3_7]; decide
    · rw [key 8 3 _ DP.v3_8]; decide
    · rw [key 9 3 _ DP.v3_9]; decide
    · rw [key 10 3 _ DP.v3_10]; decide
    · rw [key 11 3 _ DP.v3_11]; decide
    · rw [key 5 4 _ DP.v4_5]; decide
    · rw [key 6 4 _ DP.v4_6]; decide
    · rw [key 7 4 _ DP.v4_7]; decide
    · rw [key 8 4 _ DP.v4_8]; decide
    · rw [key 9 4 _ DP.v4_9]; decide
    · rw [key 10 4 _ DP.v4_10]; decide
    · rw [key 11 4 _ DP.v4_11]; decide
    · rw [key 5 5 _ DP.v5_5]; decide
    · rw [key 6 5 _ DP.v5_6]; decide
    · rw [key 7 5 _ DP.v5_7]; decide
    · rw [key 8 5 _ DP.v5_8]; decide
    · rw [key 9 5 _ DP.v5_9]; decide
    · rw [key 10 5 _ DP.v5_10]; decide
    · rw [key 11 5 _ DP.v5_11]; decide

/-- **Theorem 1.1, without premises.** For every split `(a, b)` with `a + b = 8`, `1 ≤ a ≤ b`, the
remainder `R_{(a,b)}` is piecewise polynomial on `m, n ≥ 2` with every piece of total degree at most
`5`: it agrees with one polynomial of total degree `≤ 5` on `m, n ≥ 7`, with a polynomial of degree
`≤ 5` in `n` on each boundary row `m ∈ {2,…,6}`, `n ≥ 7`, and with a polynomial of degree `≤ 5` in
`m` on each boundary column `n ∈ {2,…,6}`, `m ≥ 7`. -/
theorem degree_eight (a b : ℕ) (hab : a + b = 8) (ha : 1 ≤ a) (hle : a ≤ b) :
    (∃ P : MvPolynomial (Fin 2) ℚ, P.totalDegree ≤ 5 ∧
      ∀ m n : ℕ, 7 ≤ m → 7 ≤ n → (R a b m n : ℚ) = MvPolynomial.eval ![(m : ℚ), n] P) ∧
    (∀ m, 2 ≤ m → m ≤ 6 → ∃ p : Polynomial ℚ, p.natDegree ≤ 5 ∧
      ∀ n : ℕ, 7 ≤ n → (R a b m n : ℚ) = p.eval (n : ℚ)) ∧
    (∀ n, 2 ≤ n → n ≤ 6 → ∃ p : Polynomial ℚ, p.natDegree ≤ 5 ∧
      ∀ m : ℕ, 7 ≤ m → (R a b m n : ℚ) = p.eval (m : ℚ)) :=
  degree_eight_remainder_bound guptaInputs transferTables a b hab ha hle

/-- **Propositions 6.1 and 7.1, without premises.** -/
theorem aggregate_eight :
    (∀ m n : ℕ, 7 ≤ m → 7 ≤ n → (E8 m n : ℚ) = p8hat m n) ∧
    (∀ m n : ℕ, 7 ≤ m → 7 ≤ n → (A8 m n : ℚ) = ev6 a8c m n) ∧
    (∀ i j, 5 < i + j → a8c i j = 0) ∧ a8c 5 0 = 2 / 15 ∧
    ∃ P : MvPolynomial (Fin 2) ℚ, P.totalDegree ≤ 5 ∧
      ∀ m n : ℕ, 7 ≤ m → 7 ≤ n → (A8 m n : ℚ) = MvPolynomial.eval ![(m : ℚ), n] P :=
  aggregate_degree_five guptaInputs transferTables

end Miura8
