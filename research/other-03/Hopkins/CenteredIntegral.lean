import Hopkins.InnerInvariant

/-!
# Exact centered tail integral on the nonvanishing region

The averaging operators stay inside the actual integrals. A change of
tail radii is justified by the preceding invariant Laurent functional.
All trace denominators are guarded by the frequency-wise nonvanishing
hypothesis. Outside that region the division-free formula in SymCore
continues to hold.
-/
noncomputable section
namespace Hopkins
open MeasureTheory OPAC038
variable {d e : ℕ}

theorem tracePower_reindex (z : Fin d → ℂˣ) (π : Equiv.Perm (Fin d)) (k : ℕ) :
    tracePower (z ∘ π) k = tracePower z k :=
  Equiv.sum_comp π (fun i => (z i : ℂ) ^ k)

theorem crossProduct_reindex (z : Fin d → ℂˣ) (π : Equiv.Perm (Fin d)) (w : Fin e → ℂˣ) :
    crossProduct (z ∘ π) w = crossProduct z w := by
  apply Finset.prod_congr rfl
  intro j _
  exact Equiv.prod_comp π (fun i => 1 - (w j : ℂ) / (z i : ℂ))

theorem traceCorrection_reindex (z : Fin d → ℂˣ) (π : Equiv.Perm (Fin d)) (w : Fin e → ℂˣ)
    (n : ℕ) (f : ℕ → ℕ) :
    traceCorrection n f (z ∘ π) w = traceCorrection n f z w := by
  simp only [traceCorrection,tracePower_reindex]

theorem crossProduct_reindex_tail (z : Fin d → ℂˣ) (w : Fin e → ℂˣ) (π : Equiv.Perm (Fin e)) :
    crossProduct z (w ∘ π) = crossProduct z w :=
  Equiv.prod_comp π (fun j => ∏ i, (1 - (w j : ℂ) / (z i : ℂ)))

theorem traceCorrection_reindex_tail (z : Fin d → ℂˣ) (w : Fin e → ℂˣ) (π : Equiv.Perm (Fin e))
    (n : ℕ) (f : ℕ → ℕ) :
    traceCorrection n f z (w ∘ π) = traceCorrection n f z w := by
  simp only [traceCorrection,tracePower_reindex]

def tailAverage (t₁ t₂ L : ℕ) (w : Fin 8 → ℂˣ) : ℂ :=
  (1440:ℂ)⁻¹ * ∑ σ : ClusterPerm,
    targetProduct (tail t₁ t₂ L) (w ∘ clusterPerm σ) * weylProduct (w ∘ clusterPerm σ)

theorem averageKernel_centered (H : List ℕ) (t₁ t₂ L n : ℕ) (hL : 3 ≤ L) (hn : 0 < n)
    (f : ℕ → ℕ) (z : Fin d → ℂˣ) (w : Fin 8 → ℂˣ) (c : ℂˣ)
    (hl : H.length = d) (hD : tailDegree t₁ t₂ L ≤ f 1)
    (hm : tracePower z 1 = (d : ℂ) * (c : ℂ))
    (h : ∀ k, 1 ≤ k → k ≤ n → f k ≠ 0 → tracePower z k ≠ 0) :
    averageKernel H t₁ t₂ L n f z (scaled c w) =
      (targetProduct H z * weylProduct z * corePowers n (omitOnes f (tailDegree t₁ t₂ L)) z) *
        (d : ℂ) ^ tailDegree t₁ t₂ L *
        (tailAverage t₁ t₂ L w * traceCorrection n f (scaled c⁻¹ z) w *
          crossProduct (scaled c⁻¹ z) w) := by
  unfold averageKernel tailAverage
  simp only [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [show (fun i => scaled c w (clusterPerm σ i)) = scaled c (w ∘ clusterPerm σ) from rfl,
    eightKernel_centered H t₁ t₂ L n hL hn f z _ c hl hD hm h,
    traceCorrection_reindex_tail,crossProduct_reindex_tail]
  ring

variable {g g' : ℂ → ℂ} {q₁ q₂ u v : ℝ} {a b : ℂ}

/-- The unscaled, two-cluster tail integral with exact trace corrections
on the normalized list y. -/
def centeredTail (ha : PeakWitness g q₁ u a) (hb : PeakWitness g' q₂ v b)
    (A : Layout) (L n : ℕ) (f : ℕ → ℕ) (y : Fin d → ℂˣ) : ℂ :=
  let C := peakContours ha hb
  ∫ t, contourJacobian C t * (tailAverage A.first A.second L (contourNodes C t) *
      traceCorrection n f y (contourNodes C t) * crossProduct y (contourNodes C t)) ∂cubeMeasure 7

theorem centeredTail_reindex (ha : PeakWitness g q₁ u a) (hb : PeakWitness g' q₂ v b)
    (A : Layout) (L n : ℕ) (f : ℕ → ℕ) (y : Fin d → ℂˣ) (π : Equiv.Perm (Fin d)) :
    centeredTail ha hb A L n f (y ∘ π) = centeredTail ha hb A L n f y := by
  simp only [centeredTail,traceCorrection_reindex,crossProduct_reindex]

theorem peakIntegral_centered (ha : PeakWitness g q₁ u a) (hb : PeakWitness g' q₂ v b)
    (A : Layout) (L n : ℕ) (hL : 3 ≤ L) (hn : 0 < n) (f : ℕ → ℕ)
    (z : Fin A.H.length → ℂˣ) (ρ : Fin 8 → ℂˣ) (c : ℂˣ)
    (hD : tailDegree A.first A.second L ≤ f 1)
    (hm : tracePower z 1 = (A.H.length : ℂ) * (c : ℂ))
    (h : ∀ k, 1 ≤ k → k ≤ n → f k ≠ 0 → tracePower z k ≠ 0) :
    peakIntegral ha hb A L n f z ρ =
      (targetProduct A.H z * weylProduct z *
        corePowers n (omitOnes f (tailDegree A.first A.second L)) z) *
        (A.H.length : ℂ) ^ tailDegree A.first A.second L *
        centeredTail ha hb A L n f (scaled c⁻¹ z) := by
  rw [peakIntegral_independent ha hb A L n hn f z ρ (fun _ => c)]
  unfold peakIntegral centeredTail
  let C := peakContours ha hb
  have e (t : Fin 8 → ℝ) := averageKernel_centered A.H A.first A.second L n hL hn f z
    (contourNodes C t) c rfl hD hm h
  dsimp only
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  change contourJacobian C t * averageKernel A.H A.first A.second L n f z
    (scaled c (contourNodes C t)) = _
  rw [e t, mul_left_comm]

/-- Exact division by the common scalar mean at the level of the two
permutation-averaged integrands. No division by the core density is used. -/
theorem symPeak_centered (ha : PeakWitness g q₁ u a) (hb : PeakWitness g' q₂ v b)
    (A : Layout) (L n : ℕ) (hL : 3 ≤ L) (hn : 0 < n) (f : ℕ → ℕ)
    (z : Fin A.H.length → ℂˣ) (c : ℂˣ)
    (hD : tailDegree A.first A.second L ≤ f 1)
    (hm : tracePower z 1 = (A.H.length : ℂ) * (c : ℂ))
    (h : ∀ k, 1 ≤ k → k ≤ n → f k ≠ 0 → tracePower z k ≠ 0) :
    symPeak ha hb A L n f z = symCore A L n f z *
      (A.H.length : ℂ) ^ tailDegree A.first A.second L *
      centeredTail ha hb A L n f (scaled c⁻¹ z) := by
  unfold symPeak symCore coreAvg
  simp only [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro π _
  rw [peakIntegral_centered ha hb A L n hL hn f (z ∘ π) _ c hD
    ((tracePower_reindex z π 1).trans hm)
    (fun k hk hn hf => (tracePower_reindex z π k).trans_ne (h k hk hn hf))]
  rw [show scaled c⁻¹ (z ∘ π) = (scaled c⁻¹ z) ∘ π from rfl,centeredTail_reindex]
  ring

end Hopkins
