import Hopkins.CenteredIntegral

/-!
# Replacing a limiting contour by a moving contour

Both paths have the same Laurent moments. These identities allow a
change of the witnesses or of the phase at fixed degree, without any
pointwise choice of branches of the logarithm of a power sum. The
identity for the normalized tail requires nonzero active traces.
-/
noncomputable section
namespace Hopkins
open MeasureTheory

variable {g₁ g₂ G₁ G₂ : ℂ → ℂ} {q₁ q₂ Q₁ Q₂ u v U V : ℝ} {a b z w : ℂ}

theorem peakIntegral_change_witness
    (ha : PeakWitness g₁ q₁ u a) (hb : PeakWitness g₂ q₂ v b)
    (hz : PeakWitness G₁ Q₁ U z) (hw : PeakWitness G₂ Q₂ V w)
    (A : Layout) (L n : ℕ) (hn : 0 < n) (f : ℕ → ℕ) (y : Fin A.H.length → ℂˣ)
    (ρ σ : Fin 8 → ℂˣ) :
    peakIntegral ha hb A L n f y ρ = peakIntegral hz hw A L n f y σ := by
  have h := peak_contour_moments ha hb ρ
  rw [peakIntegral_as_unaveraged ha hb A L n hn f y ρ h,
    peakIntegral_as_unaveraged hz hw A L n hn f y σ h]

theorem symPeak_independent
    (ha : PeakWitness g₁ q₁ u a) (hb : PeakWitness g₂ q₂ v b)
    (hz : PeakWitness G₁ Q₁ U z) (hw : PeakWitness G₂ Q₂ V w)
    (A : Layout) (L n : ℕ) (hn : 0 < n) (f : ℕ → ℕ) (y : Fin A.H.length → ℂˣ) :
    symPeak ha hb A L n f y = symPeak hz hw A L n f y := by
  unfold symPeak coreAvg
  congr 1
  refine Finset.sum_congr rfl fun π _ => ?_
  exact peakIntegral_change_witness ha hb hz hw A L n hn f (y ∘ π) (fun _ => 1) (fun _ => 1)

/-- Transfer to the moving peaks first, then extract their centered
tail factor. The original peak witnesses and the new ones can come
from different analytic phases. -/
theorem symPeak_moving_centered
    (ha : PeakWitness g₁ q₁ u a) (hb : PeakWitness g₂ q₂ v b)
    (hz : PeakWitness G₁ Q₁ U z) (hw : PeakWitness G₂ Q₂ V w)
    (A : Layout) (L n : ℕ) (hL : 3 ≤ L) (hn : 0 < n) (f : ℕ → ℕ)
    (y : Fin A.H.length → ℂˣ) (c : ℂˣ)
    (hD : tailDegree A.first A.second L ≤ f 1)
    (hm : tracePower y 1 = (A.H.length : ℂ) * (c : ℂ))
    (h : ∀ k, 1 ≤ k → k ≤ n → f k ≠ 0 → tracePower y k ≠ 0) :
    symPeak ha hb A L n f y = symCore A L n f y *
      (A.H.length : ℂ) ^ tailDegree A.first A.second L *
      centeredTail hz hw A L n f (scaled c⁻¹ y) :=
  (symPeak_independent ha hb hz hw A L n hn f y).trans
    (symPeak_centered hz hw A L n hL hn f y c hD hm h)

end Hopkins
