import Hopkins.TCFarIntegral
import Hopkins.TCTruncate

/-!
# Exterior bound with exact traces above the tail degree

After extracting the high-frequency product, the majorant and padding
are required only on frequencies up to the tail degree.
-/
noncomputable section
namespace Hopkins
open Finset MeasureTheory

def farSharp (A : Layout) (L n : ℕ) (f : ℕ → ℕ) (C : ℕ → ℝ)
    (z : Fin A.H.length → ℂˣ) : ℝ :=
  farMajor A L n (lowProfile (tailDegree A.first A.second L) f) C z *
    ‖corePowers n (highProfile (tailDegree A.first A.second L) f) z‖

variable {g g' : ℂ → ℂ} {q₁ q₂ u v : ℝ} {a b : ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem tc_far_sharp (ha : PeakWitness g q₁ u a) (hb : PeakWitness g' q₂ v b)
    (A : Layout) (L n : ℕ) (hn : 0 < n) (f : ℕ → ℕ) (C : ℕ → ℝ)
    (z : Fin A.H.length → ℂˣ) (hL : 3 ≤ L) (hr : 1 ≤ A.H.length) (hrn : A.H.length ≤ n)
    (hf : ∑ k ∈ range n, f (k+1) ≤ n) (hD : tailDegree A.first A.second L ≤ f 1)
    (hz : ∀ i, ‖(z i:ℂ)⁻¹‖ ≤ 2) (hz₁ : ‖tracePower z 1‖ ≤ 2*(A.H.length:ℝ))
    (hC : ∀ k, 1 ≤ k → k ≤ tailDegree A.first A.second L → 0 < omitOnes f (tailDegree A.first A.second L) k →
      Real.exp (1/2) ≤ C k) :
    ‖symPeak ha hb A L n f z‖ ≤
      farFactor A.H.length n (tailDegree A.first A.second L) * farSharp A L n f C z := by
  let D := tailDegree A.first A.second L
  have hD₁ : 1 ≤ D := by unfold D tailDegree; omega
  have hf' : ∑ k ∈ range n, lowProfile D f (k+1) ≤ n := by
    refine le_trans (sum_le_sum ?_) hf
    intro i _
    unfold lowProfile
    split <;> omega
  have hD' : D ≤ lowProfile D f 1 := by
    rw [lowProfile,if_pos hD₁]
    exact hD
  have hC' (k : ℕ) (hk : 1 ≤ k) (_ : k ≤ n) (ho : 0 < omitOnes (lowProfile D f) D k) :
      Real.exp (1/2) ≤ C k := by
    by_cases h : k ≤ D
    · apply hC k hk h
      simpa only [omitOnes,lowProfile,if_pos h,D] using ho
    · simp [omitOnes,lowProfile,h] at ho
  rw [symPeak_truncate ha hb A L n hn f z hL hz,norm_mul,farSharp,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (tc_far ha hb A L n hn (lowProfile D f) C z hL hr hrn hf' hD' hz hz₁ hC') (norm_nonneg _)

theorem tc_far_sharp_integral (ha : PeakWitness g q₁ u a) (hb : PeakWitness g' q₂ v b)
    (A : Layout) (L n : ℕ) (hn : 0 < n) (f : ℕ → ℕ) (C : Ω → ℕ → ℝ)
    {Z : Ω → Fin A.H.length → ℂˣ} {J : Ω → ℂ} {G : Set Ω}
    (hL : 3 ≤ L) (hr : 1 ≤ A.H.length) (hrn : A.H.length ≤ n)
    (hf : ∑ k ∈ range n, f (k+1) ≤ n) (hD : tailDegree A.first A.second L ≤ f 1)
    (hG : MeasurableSet G) (hm : CoreMoments μ Z J)
    (hz : ∀ x ∈ Gᶜ, ∀ i, ‖(Z x i:ℂ)⁻¹‖ ≤ 2)
    (hz₁ : ∀ x ∈ Gᶜ, ‖tracePower (Z x) 1‖ ≤ 2*(A.H.length:ℝ))
    (hC : ∀ x ∈ Gᶜ, ∀ k, 1 ≤ k → k ≤ tailDegree A.first A.second L → 0 < omitOnes f (tailDegree A.first A.second L) k →
      Real.exp (1/2) ≤ C x k)
    (hi : IntegrableOn (fun x => ‖J x‖ * farSharp A L n f (C x) (Z x)) Gᶜ μ) :
    (∫ x in Gᶜ, ‖J x * symPeak ha hb A L n f (Z x)‖ ∂μ) ≤
      farFactor A.H.length n (tailDegree A.first A.second L) *
      ∫ x in Gᶜ, ‖J x‖ * farSharp A L n f (C x) (Z x) ∂μ := by
  rw [← integral_const_mul]
  apply setIntegral_mono_on (sym_extraction ha hb A L n hn f hm).1.norm.integrableOn
    (Integrable.const_mul hi _) hG.compl
  intro x hx
  rw [norm_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (tc_far_sharp ha hb A L n hn f (C x) (Z x)
    hL hr hrn hf hD (hz x hx) (hz₁ x hx) (hC x hx)) (norm_nonneg _)

end Hopkins
