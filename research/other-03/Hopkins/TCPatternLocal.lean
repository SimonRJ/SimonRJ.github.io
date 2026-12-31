import Hopkins.TCPatternCore

/-!
# Pointwise reduction of the exterior hypotheses

The same padded absolute density dominates the core on every pattern.
A lower bound for the reference trace, with a loss of three per changed
label, also gives the active-frequency condition needed on small patterns.
-/
noncomputable section
namespace Hopkins
open Finset

theorem tc_pattern_core_bound (A : Layout) (L n : ℕ) (f : ℕ → ℕ) (C : ℕ → ℝ)
    (z : Fin A.H.length → ℂˣ) (hL : 3 ≤ L)
    (hC : ∀ k, 1 ≤ k → k ≤ tailDegree A.first A.second L →
      0 < omitOnes f (tailDegree A.first A.second L) k → Real.exp (1/2) ≤ C k) :
    ‖symCore A L n f z‖ ≤ farSharp A L n f C z := by
  let d := tailDegree A.first A.second L
  have hd : 1 ≤ d := by unfold d tailDegree; omega
  have he : corePowers n (omitOnes f d) z =
      corePowers n (omitOnes (lowProfile d f) d) z * corePowers n (highProfile d f) z := by
    rw [corePowers, corePowers, corePowers, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    by_cases hi : i+1 ≤ d
    · simp [omitOnes, lowProfile, highProfile, hi]
    · simp [omitOnes, lowProfile, highProfile, hi, show i ≠ 0 by omega]
  rw [symCore_eq_coreWeyl, he, ← mul_assoc, norm_mul, farSharp]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [norm_mul, farMajor]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simp only [corePowers, norm_prod, norm_pow]
  refine prod_le_prod (fun _ _ => by positivity) ?_
  intro i _
  by_cases hi : i+1 ≤ d
  · have eq : omitOnes (lowProfile d f) d (i+1) = omitOnes f d (i+1) := by
      simp only [omitOnes, lowProfile, if_pos hi]
    rw [eq]
    by_cases h : omitOnes f d (i+1) = 0
    · simp [h, lowMajorant]
    have hc := (Real.exp_pos _).trans_le (hC (i+1) (by omega) hi (Nat.pos_of_ne_zero h))
    simpa using low_depletion (norm_nonneg (tracePower z (i+1))) hc
      (Nat.zero_le (omitOnes f d (i+1)))
  · change ‖tracePower z (i+1)‖ ^ omitOnes (lowProfile d f) d (i+1) ≤
      lowMajorant _ _ (omitOnes (lowProfile d f) d (i+1))
    simp [omitOnes, lowProfile, hi, lowMajorant]

variable {r n : ℕ} {z w : Fin r → ℂˣ} {ε η N m δ : ℝ} {p : Finset (Fin r)}
  {f : ℕ → ℕ}

theorem tc_pattern_trace_change (k : ℕ) (hp : ∀ i, i ∉ p → z i = w i)
    (hc : ∀ i ∈ p, ‖(w i:ℂ)^k - (z i:ℂ)^k‖ ≤ 3)
    (hw : N/2 ≤ ‖tracePower w k‖) :
    N/2 ≤ ‖tracePower z k‖ + 3*p.card := by
  refine (hw.trans (norm_le_norm_add_norm_sub (tracePower z k) _)).trans ?_
  apply add_le_add le_rfl
  rw [tracePower, tracePower, norm_sub_rev, ← sum_sub_distrib]
  rw [← sum_subset (subset_univ p) (by
    intro i _ hi
    rw [hp i hi, sub_self])]
  apply (norm_sum_le _ _).trans
  exact (sum_le_card_nsmul p _ 3 hc).trans_eq (by rw [nsmul_eq_mul, mul_comm])

theorem tc_pattern_moduli (he : ε ≤ 1/2) (hz : ∀ i, |‖(z i:ℂ)‖-1| ≤ ε) :
    (∀ i, ‖(z i:ℂ)⁻¹‖ ≤ 2) ∧ ‖tracePower z 1‖ ≤ 2*(r:ℝ) := by
  constructor
  · intro i
    rw [norm_inv, inv_le_comm₀ (norm_pos_iff.mpr (Units.ne_zero _)) (by norm_num)]
    linarith only [(abs_le.mp (hz i)).1, he]
  · simp only [tracePower, pow_one]
    apply (norm_sum_le _ _).trans
    apply (sum_le_card_nsmul univ _ 2 (fun i _ => by
      linarith only [he, (abs_le.mp (hz i)).2])).trans_eq
    rw [card_fin, nsmul_eq_mul, mul_comm]

theorem tc_pattern_near {u : ℂ} (hN : 8 ≤ N) (hr : N ≤ r)
    (hε : 0 < ε) (he : ε ≤ 1/2) (hη : η ≤ ε) (hm : m ≤ ε*N/20)
    (hp : (p.card:ℝ) ≤ m/10) (hz : ∀ i, |‖(z i:ℂ)‖-1| ≤ ε)
    (hu : ‖u‖ = 1) (hδ : 0 ≤ δ) (hδ' : δ ≤ ε) (hδr : 4*(r:ℝ)*δ^2 ≤ η)
    (hnear : ∀ i, i ∉ p → ‖(z i:ℂ)-u‖ ≤ δ)
    (htrace : ∀ k, 1 ≤ k → k ≤ n → f k ≠ 0 →
      N/2 ≤ ‖tracePower z k‖ + 3*p.card) :
    NearCore n f ε (η + 36*p.card) z := by
  have hn₀ : 0 ≤ N := by linarith
  have hb : (p.card:ℝ) ≤ ε*N/200 := by linarith only [hp, hm]
  have hl : 0 ≤ ε * N := mul_nonneg hε.le hn₀
  refine ⟨u, δ, p, hu, hδ, hnear, hz, hδ', ?_, ?_, ?_⟩
  · linarith only [hb, hl, mul_le_mul_of_nonneg_left hr hε.le]
  · linarith only [hδr]
  intro k hk hk' hf
  have ht : N/3 ≤ ‖tracePower z k‖ := by
    linarith only [htrace k hk hk' hf, hb, mul_le_mul_of_nonneg_right he hn₀, hn₀]
  linarith only [hδr, hη, hb, mul_le_mul_of_nonneg_left hN hε.le,
    mul_le_mul_of_nonneg_left ht hε.le, hl]

end Hopkins
