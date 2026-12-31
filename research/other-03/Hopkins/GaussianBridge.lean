import Hopkins.LeadingScale

/-!
# Normalization of the balanced Gaussian expression

This calculation counts the balanced placements of the common local
Gaussian value. It does not identify that expression with an integral
over the original contours.
-/
noncomputable section
namespace Hopkins
open scoped ComplexConjugate

/-- Gaussian integrals for m occurrences on each of two conjugate arcs. -/
def pairMass (m : ℕ) (α β : ℂ) : ℂ :=
  (α ^ (m^2) * complexMass m (β * α^2)) *
    (conj α ^ (m^2) * complexMass m (conj β * conj α ^ 2))

/-- Count the placements at the minimum exponent and divide by both
permutation orders. Each mass includes its logarithmic measure factor. -/
def averagedGaussian (A : ℕ → ℝ) (g : ℂ → ℂ) (p q : ℝ) (L : ℕ) (z w α δ : ℂ) : ℂ :=
  let count := (twoSixAssignments.filter (fun i => twoSixPower i = 10)).card
  (count : ℂ) / ((Nat.factorial 2 : ℂ) * (Nat.factorial 6 : ℂ)) *
    pairMass 1 α (saddleBeta g p z) * pairMass 3 δ (saddleBeta g q w) *
    saddleTailFactor A L z w

theorem averaged_gaussian_eq (A : ℕ → ℝ) (g : ℂ → ℂ) (p q : ℝ) (L : ℕ) (z w : ℂ)
    {α δ : ℂ} (ha : ‖α‖ = 1) (hd : ‖δ‖ = 1)
    (hz : 0 < (saddleBeta g p z * α ^ 2).re) (hw : 0 < (saddleBeta g q w * δ ^ 2).re) :
    averagedGaussian A g p q L z w α δ =
      (twoSixGaussian : ℂ) * signedMultiplier A g p q L z w := by
  unfold averagedGaussian
  rw [two_six_count]
  dsimp only
  rw [pairMass, pairMass, paired_gaussian_mass 1 ha hz, paired_gaussian_mass 3 hd hw,
    twoSixGaussian, signedMultiplier]
  norm_num [Nat.factorial]
  ring

theorem PeakWitness.gaussian_direction {g : ℂ → ℂ} {q u : ℝ} {z : ℂ}
    (h : PeakWitness g q u z) (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) :
    ∃ α : ℂ, ‖α‖ = 1 ∧ 0 < (saddleBeta g q z * α ^ 2).re := by
  obtain ⟨c,hc,_,_,t,ht,rfl,_,_,hp,_⟩ := h
  have hb := hc.disk t ⟨ht.1.le,ht.2.le⟩
  have hn := norm_pos_iff.mp hb.1
  exact ⟨unitTangent c t, unit_tangent_norm hp hn, peak_tangent_descent
    (hg.analyticAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hb.2))) hn hp⟩

/-- The positive exponential and rank factors restored, using the actual
rounded lengths and the finite column phase. -/
theorem column_gaussian_scale [Palette] (q L j n : ℕ) (f : ℕ → ℕ) (z w : ℂ)
    (hg : DifferentiableOn ℂ (columnPhase f (paperRank q L j n : ℝ)) (Metric.ball 0 1))
    {u v : ℝ}
    (hz : PeakWitness (columnPhase f (paperRank q L j n : ℝ))
      (((ratioLayout paperScale paperCore q L j n).first:ℝ) / paperRank q L j n) u z)
    (hw : PeakWitness (columnPhase f (paperRank q L j n : ℝ))
      (((ratioLayout paperScale paperCore q L j n).second:ℝ) / paperRank q L j n) v w) :
    let r := (paperRank q L j n : ℝ)
    let A := columnCouplingCoeff f r
    let g := columnPhase f r
    let C := ratioLayout paperScale paperCore q L j n
    let p₁ := (C.first:ℝ) / r
    let p₂ := (C.second:ℝ) / r
    ∃ α δ : ℂ, ‖α‖ = 1 ∧ ‖δ‖ = 1 ∧
      0 < (saddleBeta g p₁ z * α ^ 2).re ∧ 0 < (saddleBeta g p₂ w * δ ^ 2).re ∧
      ((r ^ (paperTailDegree q L j n) / r ^ 10 *
         Real.exp (r * leadingCost q L j n f z w) : ℝ) : ℂ) *
        averagedGaussian A g p₁ p₂ L z w α δ =
      (leadingScale q L j n f z w : ℂ) * columnMultiplier f q L j n z w := by
  obtain ⟨α,ha,ha'⟩ := hz.gaussian_direction hg
  obtain ⟨δ,hd,hd'⟩ := hw.gaussian_direction hg
  refine ⟨α,δ,ha,hd,ha',hd',?_⟩
  rw [averaged_gaussian_eq _ _ _ _ _ _ _ ha hd ha' hd']
  simp only [leadingScale,columnMultiplier,Complex.ofReal_mul,Complex.ofReal_div]
  ring

end Hopkins
