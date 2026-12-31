import Mathlib.Algebra.Polynomial.Eval.Degree
import Other02.Main
import Other02.Model
import Other02.PolyCount
import Other02.Growth

/-!
# The inputs of the paper's argument, proved

* `Nsplit_col`, `Nsplit_row`, `Nsplit_high`: the paper's Theorem 3.1.
* `E8_symm_poly`: Gupta's Theorem 8.9 for `d = 8`.
* `E8_growth6`: `E₈(m, n) = O((m + n)⁶)`, stronger than the paper's Lemma 4.1.
* `R44_nonneg`: the nontrivial case of Gupta's Lemmas 6.2 and 6.3 for `d = 8`.
-/

open Finset

namespace Miura8

/-! ### Counts as transfer sums -/

lemma Nsplit_eq_total (L k a b : ℕ) : Nsplit (L + 2) (k + 1) a b = total L k (dl a b) := by
  classical
  haveI := Fintype.ofFinite (HeightFn (L + 2) (k + 1))
  rw [← heightFn_sum, Nsplit, Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
  apply sum_congr rfl; intro f _
  unfold dl; congr 1

lemma Ecount_eq_total (L k d : ℕ) : Ecount (L + 2) (k + 1) d = total L k (dd d) := by
  classical
  haveI := Fintype.ofFinite (HeightFn (L + 2) (k + 1))
  rw [← heightFn_sum, Ecount, Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
  apply sum_congr rfl; intro f _
  unfold dd; congr 1

/-- Transposition keeps minima and maxima apart. -/
theorem Nsplit_transpose (m n a b : ℕ) : Nsplit m n a b = Nsplit n m a b := by
  unfold Nsplit
  apply Nat.card_congr
  exact
    { toFun := fun f => ⟨f.1.transpose, by rw [numMin_transpose, numMax_transpose]; exact f.2⟩
      invFun := fun f => ⟨f.1.transpose, by rw [numMin_transpose, numMax_transpose]; exact f.2⟩
      left_inv := fun f => by ext1; exact HeightFn.transpose_transpose _
      right_inv := fun f => by ext1; exact HeightFn.transpose_transpose _ }

/-! ### From binomial form to coefficients -/

lemma choose_poly : ∀ k : ℕ, ∃ p : Polynomial ℚ, p.natDegree ≤ k ∧ ∀ x : ℕ, (x.choose k : ℚ) = p.eval (x : ℚ)
  | 0 => ⟨1, by simp, by simp⟩
  | k + 1 => by
    obtain ⟨p, hp, he⟩ := choose_poly k
    refine ⟨Polynomial.C (1 / ((k : ℚ) + 1)) * (p * (Polynomial.X - Polynomial.C (k : ℚ))), ?_, ?_⟩
    · refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_mul_le.trans ?_)
      exact add_le_add hp (Polynomial.natDegree_X_sub_C_le _)
    · intro x
      have h := Nat.choose_succ_right_eq x k
      have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, ← he]
      have h' : (x.choose (k + 1) : ℚ) * (k + 1) = x.choose k * ((x : ℚ) - k) := by
        rcases Nat.lt_or_ge x k with hx | hx
        · rw [Nat.choose_eq_zero_of_lt hx, Nat.choose_eq_zero_of_lt (by omega)]; simp
        · rw [← Nat.cast_sub hx]; exact_mod_cast h
      field_simp; linarith

/-- A combination of `C(x - 7, k)`, `k < 7`, has degree at most `6` in `x`. -/
lemma binom_to_ev6u : ∃ q : ℕ → ℕ → ℚ, ∀ k < 7, ∀ x : ℕ, (x.choose k : ℚ) = ev6u (q k) ((7 + x : ℕ) : ℚ) := by
  have : ∀ k, ∃ q : ℕ → ℚ, k < 7 → ∀ x : ℕ, (x.choose k : ℚ) = ev6u q ((7 + x : ℕ) : ℚ) := by
    intro k
    obtain ⟨p, hp, he⟩ := choose_poly k
    refine ⟨(p.comp (Polynomial.X - Polynomial.C 7)).coeff, fun hk x => ?_⟩
    have hd : (p.comp (Polynomial.X - Polynomial.C 7)).natDegree < 7 := by
      refine lt_of_le_of_lt Polynomial.natDegree_comp_le ?_
      rw [Polynomial.natDegree_X_sub_C]; omega
    rw [he, ev6u, ← Polynomial.eval_eq_sum_range' hd]
    simp
  choose q hq using this
  exact ⟨q, hq⟩

lemma evPoly_ev6u {g : ℕ → ℚ} (h : EvPoly 7 5 fun L => g (L + 2)) :
    ∃ e : ℕ → ℚ, ∀ m : ℕ, 7 ≤ m → g m = ev6u e m := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨q, hq⟩ := binom_to_ev6u
  refine ⟨fun i => ∑ k ∈ range 7, c k * q k i, fun m hm => ?_⟩
  obtain ⟨x, rfl⟩ : ∃ x, m = 7 + x := ⟨m - 7, by omega⟩
  have := hc x
  simp only [show 5 + x + 2 = 7 + x by omega] at this
  rw [this, sum_congr rfl fun k hk => by rw [hq k (mem_range.1 hk) x]]
  unfold ev6u
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro k _; ring

/-! ### Theorem 3.1 -/

lemma Nsplit_evPoly (n a b : ℕ) (hab : a + b = 8) (hn : 1 ≤ n) :
    EvPoly 7 5 fun L => (Nsplit (L + 2) n a b : ℚ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact (total_evPoly a b hab k).congr fun L => by rw [Nsplit_eq_total]

/-- **Theorem 3.1, columns.** -/
theorem Nsplit_col (a b n : ℕ) (hab : a + b = 8) (hn : 1 ≤ n) : ∃ e : ℕ → ℚ,
    ∀ m : ℕ, 7 ≤ m → (Nsplit m n a b : ℚ) = ev6u e m :=
  evPoly_ev6u (g := fun m => (Nsplit m n a b : ℚ)) (Nsplit_evPoly n a b hab hn)

/-- **Theorem 3.1, rows.** -/
theorem Nsplit_row (a b m : ℕ) (hab : a + b = 8) (hm : 1 ≤ m) : ∃ e : ℕ → ℚ,
    ∀ n : ℕ, 7 ≤ n → (Nsplit m n a b : ℚ) = ev6u e n := by
  obtain ⟨e, he⟩ := Nsplit_col a b m hab hm
  exact ⟨e, fun n hn => by rw [Nsplit_transpose, he n hn]⟩

lemma EvPoly.smul {D T : ℕ} {f : ℕ → ℚ} (r : ℚ) (hf : EvPoly D T f) :
    EvPoly D T fun L => r * f L := by
  obtain ⟨c, hc⟩ := hf
  exact ⟨fun k => r * c k, fun x => by simp only [hc, mul_sum, mul_assoc]⟩

lemma EvPoly.sum {ι : Type*} {D T : ℕ} (s : Finset ι) (f : ι → ℕ → ℚ)
    (h : ∀ i ∈ s, EvPoly D T (f i)) : EvPoly D T fun L => ∑ i ∈ s, f i L := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using EvPoly.zero D T
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

/-- A function that is polynomial in each variable separately is polynomial in both. -/
lemma bivariate {F : ℕ → ℕ → ℚ} (h1 : ∀ n, 7 ≤ n → EvPoly 7 7 fun m => F m n)
    (h2 : ∀ m, 7 ≤ m → EvPoly 7 7 fun n => F m n) :
    ∃ c : ℕ → ℕ → ℚ, ∀ m n : ℕ, 7 ≤ m → 7 ≤ n → F m n = ev6 c m n := by
  have h1' : ∀ y : ℕ, ∃ c : ℕ → ℚ, ∀ x : ℕ, F (7 + x) (7 + y) = ∑ k ∈ range 7, c k * (x.choose k : ℚ) :=
    fun y => h1 (7 + y) (by omega)
  choose c hc using h1'
  have hck : ∀ k < 7, EvPoly 7 7 fun n => c (n - 7) k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k IH =>
      intro hk
      have e : ∀ y, c y k = F (7 + k) (7 + y) + ∑ i ∈ range k, (-(k.choose i : ℚ)) * c y i := by
        intro y
        rw [hc y k]
        have : ∑ i ∈ range 7, c y i * (k.choose i : ℚ) = ∑ i ∈ range (k + 1), c y i * (k.choose i : ℚ) := by
          symm; apply sum_subset (range_mono (by omega))
          intro i _ hi
          rw [Nat.choose_eq_zero_of_lt (by simpa using hi)]; simp
        rw [this, sum_range_succ, Nat.choose_self]
        have : ∑ i ∈ range k, -(k.choose i : ℚ) * c y i = -∑ i ∈ range k, c y i * (k.choose i : ℚ) := by
          rw [← sum_neg_distrib]; apply sum_congr rfl; intro i _; ring
        rw [this]; push_cast; ring
      have h3 := (h2 (7 + k) (by omega)).add (EvPoly.sum (range k) (fun i n => -(k.choose i : ℚ) * c (n - 7) i)
        fun i hi => (IH i (mem_range.1 hi) (by have := mem_range.1 hi; omega)).smul _)
      obtain ⟨d, hd⟩ := h3
      refine ⟨d, fun y => ?_⟩
      rw [← hd y]
      simp only [Nat.add_sub_cancel_left]
      exact e y
  have hck' : ∀ k, ∃ d : ℕ → ℚ, k < 7 → ∀ y, c y k = ∑ j ∈ range 7, d j * (y.choose j : ℚ) := by
    intro k
    by_cases hk : k < 7
    · obtain ⟨d, hd⟩ := hck k hk
      exact ⟨d, fun _ y => by rw [← hd y]; simp only [Nat.add_sub_cancel_left]⟩
    · exact ⟨fun _ => 0, fun h => absurd h hk⟩
  choose d hd using hck'
  obtain ⟨q, hq⟩ := binom_to_ev6u
  refine ⟨fun i j => ∑ k ∈ range 7, ∑ l ∈ range 7, d k l * q k i * q l j, fun m n hm hn => ?_⟩
  obtain ⟨x, rfl⟩ : ∃ x, m = 7 + x := ⟨m - 7, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y, n = 7 + y := ⟨n - 7, by omega⟩
  rw [hc y x]
  have e : ∀ k ∈ range 7, c y k * (x.choose k : ℚ) = ∑ l ∈ range 7,
      d k l * ev6u (q l) ((7 + y : ℕ) : ℚ) * ev6u (q k) ((7 + x : ℕ) : ℚ) := by
    intro k hk
    rw [hd k (mem_range.1 hk) y, hq k (mem_range.1 hk) x, sum_mul]
    apply sum_congr rfl; intro l hl; rw [hq l (mem_range.1 hl) y]
  rw [sum_congr rfl e]
  generalize ((7 + x : ℕ) : ℚ) = X
  generalize ((7 + y : ℕ) : ℚ) = Y
  unfold ev6 ev6u
  simp only [mul_sum, sum_mul]
  -- reorder the four sums
  have r1 : ∀ k ∈ range 7, ∑ l ∈ range 7, ∑ i ∈ range 7, ∑ j ∈ range 7,
      d k l * (q l j * Y ^ j) * (q k i * X ^ i) =
      ∑ i ∈ range 7, ∑ j ∈ range 7, ∑ l ∈ range 7, d k l * q k i * q l j * X ^ i * Y ^ j := by
    intro k _
    rw [sum_comm]; apply sum_congr rfl; intro i _
    rw [sum_comm]; apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro l _; ring
  refine Eq.trans ?_ ((sum_congr rfl r1).trans ?_)
  · apply sum_congr rfl; intro k _; apply sum_congr rfl; intro l _
    rfl
  · rw [sum_comm]; apply sum_congr rfl; intro i _
    rw [sum_comm]

/-- **Theorem 3.1, high region.** -/
theorem Nsplit_high (a b : ℕ) (hab : a + b = 8) : ∃ c : ℕ → ℕ → ℚ,
    ∀ m n : ℕ, 7 ≤ m → 7 ≤ n → (Nsplit m n a b : ℚ) = ev6 c m n := by
  have key : ∀ n, 7 ≤ n → EvPoly 7 7 fun m => (Nsplit m n a b : ℚ) := by
    intro n hn
    obtain ⟨c, hc⟩ := Nsplit_evPoly n a b hab (by omega)
    refine ⟨c, fun x => ?_⟩
    rw [← hc x]; simp only [show 5 + x + 2 = 7 + x by omega]
  exact bivariate key fun m hm => (key m hm).congr fun n => by rw [Nsplit_transpose]

/-- **Gupta's Theorem 8.9 for `d = 8`.** -/
theorem E8_symm_poly : ∃ c : ℕ → ℕ → ℚ, (∀ i j, i < 7 → j < 7 → c i j = c j i) ∧
    ∀ m n : ℕ, 7 ≤ m → 7 ≤ n → (E8 m n : ℚ) = ev6 c m n := by
  obtain ⟨c1, h1⟩ := Nsplit_high 1 7 rfl
  obtain ⟨c2, h2⟩ := Nsplit_high 2 6 rfl
  obtain ⟨c3, h3⟩ := Nsplit_high 3 5 rfl
  obtain ⟨c4, h4⟩ := Nsplit_high 4 4 rfl
  set c : ℕ → ℕ → ℚ := fun i j => 2 * c1 i j + 2 * c2 i j + 2 * c3 i j + c4 i j with hc
  have hE : ∀ m n : ℕ, 7 ≤ m → 7 ≤ n → (E8 m n : ℚ) = ev6 c m n := by
    intro m n hm hn
    rw [E8, Ecount_eight (by omega) (by omega)]
    push_cast
    rw [h1 m n hm hn, h2 m n hm hn, h3 m n hm hn, h4 m n hm hn]
    simp only [ev6, hc, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring
  refine ⟨fun i j => (c i j + c j i) / 2, fun i j _ _ => by ring, fun m n hm hn => ?_⟩
  have e1 := hE m n hm hn
  have e2 := hE n m hn hm
  rw [show E8 n m = E8 m n from Ecount_comm 8] at e2
  have e3 : ev6 (fun i j => (c i j + c j i) / 2) m n = (ev6 c m n + ev6 c n m) / 2 := by
    have : ev6 c n m = ∑ i ∈ range 7, ∑ j ∈ range 7, c j i * (m : ℚ) ^ i * (n : ℚ) ^ j := by
      unfold ev6; rw [sum_comm]
      apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring
    rw [this]; unfold ev6
    rw [← sum_add_distrib, div_eq_mul_inv, sum_mul]
    apply sum_congr rfl; intro i _
    rw [← sum_add_distrib, sum_mul]
    apply sum_congr rfl; intro j _; ring
  rw [e3, ← e1, ← e2]; ring

/-- **Growth for every number of extrema.** `E_d(m, n) = O((m + n) ^ (d - 2))` for every `d ≥ 2`. -/
theorem Ecount_growth (d : ℕ) (hd : 2 ≤ d) : ∃ C : ℚ, ∀ m n : ℕ, 2 ≤ m → 1 ≤ n →
    (Ecount m n d : ℚ) ≤ C * ((m : ℚ) + n) ^ (d - 2) := by
  obtain ⟨C, hC⟩ := total_growth d hd
  refine ⟨|C|, fun m n hm hn => ?_⟩
  obtain ⟨L, rfl⟩ : ∃ L, m = L + 2 := ⟨m - 2, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Ecount_eq_total]
  refine (hC L k).trans ?_
  have hL : (0 : ℚ) ≤ L := Nat.cast_nonneg L
  have hk : (0 : ℚ) ≤ k := Nat.cast_nonneg k
  refine mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity) (abs_nonneg C)
  push_cast; linarith

/-- `E₈(m, n) = O((m + n)⁶)`. -/
theorem E8_growth6 : ∃ C : ℚ, ∀ m n : ℕ, 2 ≤ m → 1 ≤ n → (E8 m n : ℚ) ≤ C * ((m : ℚ) + n) ^ 6 :=
  Ecount_growth 8 (by norm_num)

/-! ### Single-side height functions -/

/-- strict minima of a line -/
def lineMin {k : ℕ} (r : Fin (k + 1) → ℤ) : ℕ := ∑ j, (hmn (ls none r j) (rs r j)).toNat
/-- strict maxima of a line -/
def lineMax {k : ℕ} (r : Fin (k + 1) → ℤ) : ℕ := ∑ j, (hmx (ls none r j) (rs r j)).toNat

/-- the number of rows of width `k + 1` with `a` minima and `b` maxima, after a left step `l` -/
noncomputable def lineCount (k : ℕ) (c : ℤ) (l : Option Bool) (a b : ℕ) : ℕ :=
  ∑ r ∈ rows k c, if ∑ j, (hmn (ls l r j) (rs r j)).toNat = a ∧
    ∑ j, (hmx (ls l r j) (rs r j)).toNat = b then 1 else 0

lemma lineCount_zero (c : ℤ) (l : Option Bool) (a b : ℕ) :
    lineCount 0 c l a b = if (hmn l none).toNat = a ∧ (hmx l none).toNat = b then 1 else 0 := by
  simp [lineCount, rows, ls_zero, rs_zero_zero]

lemma lineCount_succ (k : ℕ) (c : ℤ) (l : Option Bool) (a b : ℕ) : lineCount (k + 1) c l a b =
    ∑ x : Bool, if (hmn l (some x)).toNat ≤ a ∧ (hmx l (some x)).toNat ≤ b then
      lineCount k (c + vz x) (some x) (a - (hmn l (some x)).toNat) (b - (hmx l (some x)).toNat) else 0 := by
  rw [lineCount, sum_rows_succ]
  apply sum_congr rfl; intro x _
  have hstep : ∀ r ∈ rows k (c + vz x), ∀ g : Option Bool → Option Bool → Bool,
      ∑ j, (g (ls l (Fin.cons c r : Fin (k + 2) → ℤ) j) (rs (Fin.cons c r : Fin (k + 2) → ℤ) j)).toNat =
      (g l (some x)).toNat + ∑ j, (g (ls (some x) r j) (rs r j)).toNat := by
    intro r hr g
    have hx : decide ((Fin.cons c r : Fin (k + 2) → ℤ) 0 < (Fin.cons c r : Fin (k + 2) → ℤ) 1) = x := by
      have h1 : (Fin.cons c r : Fin (k + 2) → ℤ) 1 = c + vz x := (mem_rows.1 hr).1
      rw [h1, Fin.cons_zero]; exact lt_vz c x
    rw [Fin.sum_univ_succ, ls_zero, rs_zero, hx]
    congr 1; apply sum_congr rfl; intro j _
    rw [ls_succ, rs_succ, hx]; rfl
  split_ifs with h
  · rw [lineCount]; apply sum_congr rfl; intro r hr
    rw [hstep r hr, hstep r hr]; congr 1; apply propext; omega
  · apply sum_eq_zero; intro r hr
    rw [hstep r hr, hstep r hr, if_neg (by omega)]

lemma lineCount_none : ∀ (k : ℕ) (c : ℤ) (x : Bool), lineCount k c (some x) 0 0 = 0 := by
  intro k
  induction k with
  | zero => intro c x; rw [lineCount_zero]; cases x <;> simp
  | succ k ih => intro c x; rw [lineCount_succ, Fintype.sum_bool]; cases x <;> simp [ih]

/-- Alternating extrema: the turning points of a line are chosen freely. -/
lemma lineCount_eq : ∀ (k : ℕ) (c : ℤ) (j : ℕ),
    lineCount k c (some true) j (j + 1) = k.choose (2 * j) ∧
    lineCount k c (some false) (j + 1) j = k.choose (2 * j) ∧
    lineCount k c (some true) (j + 1) (j + 1) = k.choose (2 * j + 1) ∧
    lineCount k c (some false) (j + 1) (j + 1) = k.choose (2 * j + 1) := by
  intro k
  induction k with
  | zero =>
    intro c j
    simp only [lineCount_zero]
    cases j with
    | zero => simp
    | succ j => simp [Nat.choose_eq_zero_of_lt (show 0 < 2 * (j + 1) by omega)]
  | succ k ih =>
    intro c j
    simp only [lineCount_succ, Fintype.sum_bool]
    obtain ⟨a1, a2, a3, a4⟩ := ih (c + vz true) j
    obtain ⟨b1, b2, b3, b4⟩ := ih (c + vz false) j
    refine ⟨?_, ?_, ?_, ?_⟩
    · cases j with
      | zero =>
        simp [a1, lineCount_none]
      | succ j =>
        obtain ⟨-, -, -, b4'⟩ := ih (c + vz false) j
        simp [a1, b4', show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Nat.choose_succ_succ]; ring
    · cases j with
      | zero =>
        simp [b2, lineCount_none]
      | succ j =>
        obtain ⟨-, -, a3', -⟩ := ih (c + vz true) j
        simp [b2, a3', show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Nat.choose_succ_succ]
    · simp [a3, b2, Nat.choose_succ_succ]; ring
    · simp [a1, b4, Nat.choose_succ_succ]

/-- rows with four minima and four maxima -/
noncomputable def Q (k : ℕ) : Finset (Fin (k + 1) → ℤ) :=
  (rows k 0).filter fun r => lineMin r = 4 ∧ lineMax r = 4

lemma card_Q (k : ℕ) : (Q (k + 1)).card = 2 * k.choose 6 := by
  have h : (Q (k + 1)).card = lineCount (k + 1) 0 none 4 4 := by
    rw [Q, card_filter]; rfl
  rw [h, lineCount_succ, Fintype.sum_bool]
  have h1 := (lineCount_eq k (0 + vz true) 3).1
  have h2 := (lineCount_eq k (0 + vz false) 3).2.1
  simp only [hmn_nt, hmx_nt, hmn_nf, hmx_nf, Bool.toNat_true, Bool.toNat_false]
  norm_num at h1 h2 ⊢
  rw [h1, h2]; ring

/-- the single-side height function `r j ± i` -/
def side {L k : ℕ} (p : (Fin (k + 1) → ℤ) × Bool) : Fin (L + 2) → Fin (k + 1) → ℤ :=
  fun i j => p.1 j + vz p.2 * i.val

lemma vz_mul_lt (e : Bool) (x a b : ℤ) (h : b = a + 1) : decide (x + vz e * a < x + vz e * b) = e := by
  subst h; cases e <;> simp [vz]

lemma ls_line {k : ℕ} (e : Bool) (x : ℤ) (i : Fin (k + 1)) :
    ls none (fun i : Fin (k + 1) => x + vz e * (i.val : ℤ)) i = if i.val = 0 then none else some e := by
  unfold ls
  split_ifs with h
  · rfl
  · congr 1; exact vz_mul_lt e x _ _ (by simp; omega)

lemma rs_line {k : ℕ} (e : Bool) (x : ℤ) (i : Fin (k + 1)) :
    rs (fun i : Fin (k + 1) => x + vz e * (i.val : ℤ)) i = if i.val = k then none else some e := by
  unfold rs
  have := i.isLt
  split_ifs with h h' h'
  · omega
  · congr 1; exact vz_mul_lt e x _ _ (by simp)
  · rfl
  · omega

/-- a monotone line of length at least two has one minimum and one maximum -/
lemma line_sums {k : ℕ} (e : Bool) (x : ℤ) :
    ∑ i, (hmn (ls none (fun i : Fin (k + 2) => x + vz e * (i.val : ℤ)) i)
      (rs (fun i : Fin (k + 2) => x + vz e * (i.val : ℤ)) i)).toNat = 1 ∧
    ∑ i, (hmx (ls none (fun i : Fin (k + 2) => x + vz e * (i.val : ℤ)) i)
      (rs (fun i : Fin (k + 2) => x + vz e * (i.val : ℤ)) i)).toNat = 1 := by
  simp only [ls_line, rs_line]
  have h0 : ∀ f : Fin (k + 2) → ℕ, (∀ i, i.val ≠ 0 → f i = 0) → f 0 = 1 → ∑ i, f i = 1 := by
    intro f h1 h2
    rw [sum_eq_single 0 (fun i _ hi => h1 i fun h => hi (Fin.ext h)) (by simp), h2]
  have hl : ∀ f : Fin (k + 2) → ℕ, (∀ i, i.val ≠ k + 1 → f i = 0) → f (Fin.last (k + 1)) = 1 →
      ∑ i, f i = 1 := by
    intro f h1 h2
    rw [sum_eq_single (Fin.last (k + 1)) (fun i _ hi => h1 i fun h => hi (Fin.ext h)) (by simp), h2]
  cases e
  · constructor
    · apply hl
      · intro i hi; rw [if_neg hi]; split_ifs <;> rfl
      · simp
    · apply h0
      · intro i hi; rw [if_neg hi]; simp
      · simp
  · constructor
    · apply h0
      · intro i hi; rw [if_neg hi]; simp
      · simp
    · apply hl
      · intro i hi; rw [if_neg hi]; split_ifs <;> rfl
      · simp

lemma toNat_and (a b : Bool) : (a && b).toNat = a.toNat * b.toNat := by cases a <;> cases b <;> rfl

lemma side_counts {L k : ℕ} (p : (Fin (k + 1) → ℤ) × Bool) :
    MN (fun _ => none) (side (L := L) p) = lineMin p.1 ∧
    MX (fun _ => none) (side (L := L) p) = lineMax p.1 := by
  have hrow : ∀ i : Fin (L + 2), ∀ j, ls none (side (L := L) p i) j = ls none p.1 j ∧
      rs (side (L := L) p i) j = rs p.1 j := by
    intro i j
    unfold ls rs side
    constructor <;> split_ifs <;> simp
  constructor
  · unfold MN lineMin
    rw [sum_comm]; apply sum_congr rfl; intro j _
    simp only [hrow, toNat_and]
    rw [← mul_sum, show (fun i : Fin (L + 2) => side (L := L) p i j) =
      fun i => p.1 j + vz p.2 * (i.val : ℤ) from rfl, (line_sums p.2 (p.1 j)).1, mul_one]
  · unfold MX lineMax
    rw [sum_comm]; apply sum_congr rfl; intro j _
    simp only [hrow, toNat_and]
    rw [← mul_sum, show (fun i : Fin (L + 2) => side (L := L) p i j) =
      fun i => p.1 j + vz p.2 * (i.val : ℤ) from rfl, (line_sums p.2 (p.1 j)).2, mul_one]

/-- the single-side height function as a height function -/
def sideFn {L k : ℕ} (p : (Fin (k + 1) → ℤ) × Bool) (h0 : p.1 0 = 0) (h : RowOK p.1) :
    HeightFn (L + 2) (k + 1) where
  toFun u := side (L := L) p u.1 u.2
  isHeight := by
    have hstep : ∀ a b : Fin (k + 1), a.val + 1 = b.val → |p.1 b - p.1 a| = 1 := by
      intro a b hab
      have := h ⟨a.val, by omega⟩
      have e1 : (⟨a.val, by omega⟩ : Fin k).succ = b := by ext; simpa using hab
      have e2 : (⟨a.val, by omega⟩ : Fin k).castSucc = a := by ext; simp
      rw [e1, e2] at this; exact (abs_eq_one_iff _).2 this
    rintro ⟨i, j⟩ ⟨i', j'⟩ hu
    rw [grid_adj] at hu
    simp only [side]
    rcases hu with ⟨hu, hu'⟩ | ⟨hu | hu, hu'⟩
    · obtain rfl : j = j' := hu'
      rw [abs_eq_one_iff]
      cases p.2 <;> simp only [vz] <;> simp at hu ⊢ <;> omega
    · obtain rfl : i = i' := hu'
      rw [abs_sub_comm, add_sub_add_right_eq_sub]; exact hstep j j' hu
    · obtain rfl : i = i' := hu'
      rw [add_sub_add_right_eq_sub]; exact hstep j' j hu
  corner := by
    intro u h1 h2
    have e2 : u.2 = 0 := Fin.ext h2
    simp [side, h1, e2, h0]

lemma mem_Q {k : ℕ} {r : Fin (k + 1) → ℤ} (h : r ∈ Q k) :
    r 0 = 0 ∧ RowOK r ∧ lineMin r = 4 ∧ lineMax r = 4 := by
  obtain ⟨h1, h2⟩ := mem_filter.1 h
  exact ⟨(mem_rows.1 h1).1, (mem_rows.1 h1).2, h2⟩

/-- the four-four height functions -/
abbrev N44 (m n : ℕ) := {f : HeightFn m n // numMin f = 4 ∧ numMax f = 4}

/-- single-side functions have four minima and four maxima -/
def sideIn (L k : ℕ) (p : Q k × Bool) : N44 (L + 2) (k + 1) :=
  ⟨sideFn (L := L) (p.1.1, p.2) (mem_Q p.1.2).1 (mem_Q p.1.2).2.1, by
    have h := side_counts (L := L) (p.1.1, p.2)
    have hq := (mem_Q p.1.2).2.2
    rw [numMin_eq, numMax_eq]
    exact ⟨h.1.trans hq.1, h.2.trans hq.2⟩⟩

/-- the same on the other side -/
def sideOut (L k : ℕ) (p : Q (L + 1) × Bool) : N44 (L + 2) (k + 2) :=
  ⟨(sideIn k (L + 1) p).1.transpose, by
    rw [numMin_transpose, numMax_transpose]; exact (sideIn k (L + 1) p).2⟩

lemma sideIn_val {L k : ℕ} (p : Q k × Bool) (i : Fin (L + 2)) (j : Fin (k + 1)) :
    (sideIn L k p).1.toFun (i, j) = p.1.1 j + vz p.2 * i.val := rfl
lemma sideOut_val {L k : ℕ} (p : Q (L + 1) × Bool) (i : Fin (L + 2)) (j : Fin (k + 2)) :
    (sideOut L k p).1.toFun (i, j) = p.1.1 i + vz p.2 * j.val := rfl

lemma sideIn_injective (L k : ℕ) : Function.Injective (sideIn L k) := by
  intro p q h
  have hv : ∀ i j, p.1.1 j + vz p.2 * ((i : Fin (L + 2)).val : ℤ) = q.1.1 j + vz q.2 * i.val := by
    intro i j; rw [← sideIn_val, ← sideIn_val, h]
  have h1 : p.1 = q.1 := by
    apply Subtype.ext; funext j
    have := hv 0 j; simpa using this
  have h2 : p.2 = q.2 := by
    have := hv 1 0
    rw [h1] at this
    cases h3 : p.2 <;> cases h4 : q.2 <;> simp [h3, h4, vz] at this ⊢
  exact Prod.ext h1 h2

lemma transpose_injective (m n : ℕ) : Function.Injective (HeightFn.transpose (m := m) (n := n)) := by
  intro f g h
  rw [← HeightFn.transpose_transpose f, h, HeightFn.transpose_transpose]

lemma sideOut_injective (L k : ℕ) : Function.Injective (sideOut L k) := by
  intro p q h
  apply sideIn_injective k (L + 1)
  apply Subtype.ext
  exact transpose_injective _ _ (congrArg Subtype.val h)

lemma sides_ne (L k : ℕ) (p : Q (k + 1) × Bool) (q : Q (L + 1) × Bool) :
    sideIn L (k + 1) p ≠ sideOut L k q := by
  intro h
  have hv : ∀ j : Fin (k + 2), p.1.1 j = 0 + vz q.2 * (j.val : ℤ) := by
    intro j
    have h1 : (sideIn L (k + 1) p).1.toFun (0, j) = (sideOut L k q).1.toFun (0, j) := by rw [h]
    rw [sideIn_val, sideOut_val, (mem_Q q.1.2).1] at h1
    simpa using h1
  have h2 := (mem_Q p.1.2).2.2.1
  rw [show p.1.1 = fun j : Fin (k + 2) => 0 + vz q.2 * (j.val : ℤ) from funext hv, lineMin,
    (line_sums q.2 0).1] at h2
  omega

/-- **Gupta's Lemmas 6.2 and 6.3 for the split `4 + 4`.** -/
theorem N44_lower (L k : ℕ) : 4 * L.choose 6 + 4 * k.choose 6 ≤ Nsplit (L + 2) (k + 2) 4 4 := by
  have hinj : Function.Injective (Sum.elim (sideIn L (k + 1)) (sideOut L k)) := by
    rintro (p | p) (q | q) h
    · exact congrArg Sum.inl (sideIn_injective _ _ h)
    · exact absurd h (sides_ne L k p q)
    · exact absurd h.symm (sides_ne L k q p)
    · exact congrArg Sum.inr (sideOut_injective _ _ h)
  have := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_sum, Nat.card_prod, Nat.card_prod] at this
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_bool, card_Q] at this
  change _ ≤ Nat.card (N44 (L + 2) (k + 2))
  linarith

/-- **Nonnegative remainders.** -/
theorem R_nonneg_all (a b m n : ℕ) (hab : a + b = 8) (hm : 2 ≤ m) (hn : 2 ≤ n) : 0 ≤ R a b m n := by
  unfold R
  rw [fss_eq a b n hab, fss_eq a b m hab]
  split_ifs with h
  · obtain rfl : a = 4 := by omega
    obtain rfl : b = 4 := by omega
    obtain ⟨L, rfl⟩ : ∃ L, m = L + 2 := ⟨m - 2, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have := N44_lower L k
    simp only [Nat.add_sub_cancel]
    push_cast
    have h' : (4 * L.choose 6 + 4 * k.choose 6 : ℤ) ≤ Nsplit (L + 2) (k + 2) 4 4 := by exact_mod_cast this
    linarith
  · simp

end Miura8
