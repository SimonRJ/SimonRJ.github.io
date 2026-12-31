import Hopkins.CentralMargin
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# From exceptional label sets to exterior integrals

Any measurable finite cover suffices. The sets may overlap. The middle
bound uses the full binomial sum with the empty label set removed.
The far bound instead retains the penalty for at least m/10 labels.
-/

noncomputable section
namespace Hopkins
open Finset MeasureTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {G : Set Ω} {F α : Ω → ℝ}

theorem tc_pattern_cover {A : ι → Set Ω} {B : ι → ℝ} (s : Finset ι)
    (hG : MeasurableSet G) (hA : ∀ p, MeasurableSet (A p))
    (hcover : ∀ x ∈ G, ∃ p ∈ s, x ∈ A p)
    (hF : IntegrableOn F G μ) (hFpos : ∀ x ∈ G, 0 ≤ F x)
    (hα : IntegrableOn (fun x => α x * F x) G μ)
    (hb : ∀ p ∈ s, 0 ≤ B p)
    (hw : ∀ p ∈ s, ∀ x ∈ G ∩ A p, α x ≤ B p) :
    (∫ x in G, α x * F x ∂μ) ≤ ∑ p ∈ s, B p * ∫ x in G ∩ A p, F x ∂μ := by
  let V (p : ι) := (A p).indicator (fun x => B p * F x)
  have hi (p : ι) : Integrable (V p) (μ.restrict G) :=
    (Integrable.const_mul hF (B p)).indicator (hA p)
  have he : (∫ x in G, α x * F x ∂μ) ≤ ∫ x in G, ∑ p ∈ s, V p x ∂μ := by
    apply setIntegral_mono_on hα (integrable_finset_sum _ (fun p _ => hi p)) hG
    intro x hx
    obtain ⟨p, hp, hx'⟩ := hcover x hx
    have hn (q : ι) (hq : q ∈ s) : 0 ≤ V q x := by
      by_cases h : x ∈ A q
      · simpa only [V, Set.indicator_of_mem h] using mul_nonneg (hb q hq) (hFpos x hx)
      · simp [V, h]
    refine le_trans ?_ (single_le_sum hn hp)
    simpa only [V, Set.indicator_of_mem hx'] using
      mul_le_mul_of_nonneg_right (hw p hp x ⟨hx, hx'⟩) (hFpos x hx)
  rw [integral_finset_sum _ (fun p _ => hi p)] at he
  apply he.trans_eq
  refine sum_congr rfl fun p _ => ?_
  unfold V
  rw [setIntegral_indicator (hA p), integral_const_mul]

def patternCost (r : ℕ) (m C K : ℝ) : ℝ :=
  C * (Real.exp ((r : ℝ) * Real.exp (K - m)) - 1)

def farPatternCost (r : ℕ) (m : ℝ) : ℝ :=
  (2 : ℝ)^r * Real.exp (-(m^2)/10)

theorem tc_pattern_binomial (r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∑ p ∈ (univ : Finset (Fin r)).powerset.erase ∅, x ^ p.card) ≤
      Real.exp (r*x) - 1 := by
  have he : ∑ p ∈ (univ : Finset (Fin r)).powerset, x ^ p.card = (1+x)^r := by
    simpa using (Finset.prod_one_add (f := fun _ : Fin r => x) univ).symm
  rw [← add_sum_erase _ _ (show ∅ ∈ (univ : Finset (Fin r)).powerset by simp),
    card_empty, pow_zero] at he
  have hi : (1+x)^r ≤ Real.exp (r*x) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp x]) r
  linarith only [he, hi]

variable {r : ℕ} {A : Finset (Fin r) → Set Ω} {M m C K : ℝ}

theorem tc_pattern_middle (hM : 0 ≤ M) (hC : 0 ≤ C) (hG : MeasurableSet G)
    (hA : ∀ p, MeasurableSet (A p))
    (hcover : ∀ x ∈ G, ∃ p : Finset (Fin r), p.Nonempty ∧ x ∈ A p)
    (hF : IntegrableOn F G μ) (hFpos : ∀ x ∈ G, 0 ≤ F x)
    (hα : IntegrableOn (fun x => α x * F x) G μ)
    (hweight : ∀ p : Finset (Fin r), p.Nonempty → ∀ x ∈ G ∩ A p, α x ≤ C * Real.exp (K * p.card))
    (hbound : ∀ p : Finset (Fin r), p.Nonempty →
      (∫ x in G ∩ A p, F x ∂μ) ≤ M * Real.exp (-m * p.card)) :
    (∫ x in G, α x * F x ∂μ) ≤ M * patternCost r m C K := by
  let s := (univ : Finset (Fin r)).powerset.erase ∅
  have hs (p : Finset (Fin r)) : p ∈ s ↔ p.Nonempty := by
    simp [s, nonempty_iff_ne_empty]
  have hc : ∀ x ∈ G, ∃ p ∈ s, x ∈ A p := by
    simpa only [hs] using hcover
  refine (tc_pattern_cover (α := α) (F := F) (B := fun p : Finset (Fin r) => C * Real.exp (K * p.card)) s hG hA hc hF hFpos
    hα (fun _ _ => by positivity) (fun p hp => hweight p ((hs p).mp hp))).trans ?_
  calc
    _ ≤ ∑ p ∈ s, M * C * (Real.exp (K - m)) ^ p.card := by
      refine sum_le_sum fun p hp => ?_
      apply (mul_le_mul_of_nonneg_left (hbound p ((hs p).mp hp))
        (show 0 ≤ C * Real.exp (K * p.card) by positivity)).trans_eq
      rw [← Real.exp_nat_mul, show (p.card : ℝ) * (K-m) = K*p.card + -m*p.card by ring,
        Real.exp_add]
      ring
    _ ≤ M * patternCost r m C K := by
      rw [← Finset.mul_sum, patternCost, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (tc_pattern_binomial r (Real.exp_pos _).le)
        (mul_nonneg hM hC)

theorem tc_pattern_far (hG : MeasurableSet G)
    (hA : ∀ p, MeasurableSet (A p)) (hcover : ∀ x ∈ G, ∃ p, x ∈ A p)
    (hF : IntegrableOn F G μ) (hFpos : ∀ x ∈ G, 0 ≤ F x)
    (hbound : ∀ p, (∫ x in G ∩ A p, F x ∂μ) ≤ M * Real.exp (-(m^2)/10)) :
    (∫ x in G, F x ∂μ) ≤ M * farPatternCost r m := by
  let s := (univ : Finset (Fin r)).powerset
  have hc : ∀ x ∈ G, ∃ p ∈ s, x ∈ A p := by simpa [s] using hcover
  have he := tc_pattern_cover (α := fun _ => 1) (B := fun _ => 1) s hG hA hc hF hFpos
    (by simpa using hF) (fun _ _ => zero_le_one) (fun _ _ _ _ => le_rfl)
  simp only [one_mul] at he
  apply (he.trans (sum_le_sum (fun p _ => hbound p))).trans_eq
  rw [sum_const, nsmul_eq_mul, farPatternCost]
  simp only [s, card_powerset, card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  ring

theorem tc_pattern_far_of_count (hM : 0 ≤ M) (hm : 0 ≤ m) (hG : MeasurableSet G)
    (hA : ∀ p, MeasurableSet (A p)) (hcover : ∀ x ∈ G, ∃ p, x ∈ A p)
    (hF : IntegrableOn F G μ) (hFpos : ∀ x ∈ G, 0 ≤ F x)
    (hcount : ∀ p, (G ∩ A p).Nonempty → m / 10 ≤ p.card)
    (hbound : ∀ p, (G ∩ A p).Nonempty →
      (∫ x in G ∩ A p, F x ∂μ) ≤ M * Real.exp (-m * p.card)) :
    (∫ x in G, F x ∂μ) ≤ M * farPatternCost r m := by
  apply tc_pattern_far hG hA hcover hF hFpos
  intro p
  rcases (G ∩ A p).eq_empty_or_nonempty with h | h
  · rw [h, setIntegral_empty]
    positivity
  apply (hbound p h).trans
  apply mul_le_mul_of_nonneg_left _ hM
  rw [Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (hcount p h) hm]

end Hopkins
