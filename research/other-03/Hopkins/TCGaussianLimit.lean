import Hopkins.TCGaussianIntegral

/-!
# The normalized integral of one balanced cell

Positive real parts of the rotated Hessians follow at the specified
contour parameters from the peak hypotheses. The integral is absolutely
convergent. The factorials and the count of balanced assignments give
the limiting signed multiplier divided by forty.
-/
noncomputable section
namespace Hopkins
open MeasureTheory Metric Set

def tcLimitDensity (A : ℕ → ℝ) (g : ℂ → ℂ) (p q : ℝ) (L : ℕ)
    (a b α γ : ℂ) (y : Fin 8 → ℝ) : ℂ :=
  tcJointDensity (saddleBeta g p a) α (saddleBeta g q b) γ y *
    saddleTailFactor A L a b / (1440 * (twoSixGaussian:ℂ))

theorem tc_limit_density_evaluation (A : ℕ → ℝ) (g : ℂ → ℂ) (p q : ℝ) (L : ℕ)
    (a b α γ : ℂ) (hα : ‖α‖ = 1) (hγ : ‖γ‖ = 1)
    (ha : 0 < (saddleBeta g p a * α^2).re) (hb : 0 < (saddleBeta g q b * γ^2).re) :
    Integrable (tcLimitDensity A g p q L a b α γ) ∧
    (∫ y, tcLimitDensity A g p q L a b α γ y) = signedMultiplier A g p q L a b / 40 := by
  refine ⟨((tc_joint_integrable ha hb).mul_const _).div_const _,?_⟩
  simp only [tcLimitDensity,integral_div,integral_mul_const,tc_joint_integral hα hγ ha hb]
  have he := averaged_gaussian_eq A g p q L a b hα hγ ha hb
  unfold averagedGaussian at he
  rw [two_six_count] at he
  norm_num [Nat.factorial] at he
  have hG : (twoSixGaussian:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr twoSixGaussian_pos.ne'
  apply (div_eq_iff (mul_ne_zero (by norm_num) hG)).mpr
  linear_combination 36 * he

theorem PeakWitness.tc_tangent_data {g : ℂ → ℂ} {p u t : ℝ} {a : ℂ}
    (h : PeakWitness g p u a) (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (ht : t ∈ Ioo (0:ℝ) 1) (ha : h.curve t = a) :
    ‖unitTangent h.curve t‖ = 1 ∧
    0 < (saddleBeta g p a * unitTangent h.curve t ^ 2).re := by
  have hp := (h.peaks_of_value ht ha).1
  have h₀ := h.curve_spec.1.ne_zero (Ioo_subset_Icc_self ht)
  have h₁ : h.curve t ∈ ball (0:ℂ) 1 :=
    mem_ball_zero_iff.mpr (h.curve_spec.1.disk t (Ioo_subset_Icc_self ht)).2
  have hh := peak_tangent_descent (hg _ h₁) h₀ hp
  rw [ha] at hh
  exact ⟨unit_tangent_norm hp h₀,hh⟩

variable {x : ℕ → ℝ} {m : ℕ → ℕ} {f : ℕ → ℕ → ℕ} {q L j : ℕ}
  {u v t s : ℝ} {a b : ℂ} {z w : ℕ → ℂ} {d : ℝ}

theorem MovingSignData.tc_limit_evaluation [Palette] (h : MovingSignData x q L j u v m f a b z w d)
    (hg : AnalyticOnNhd ℂ (limitPhase x (1-1/(j:ℝ))) (ball 0 1))
    (ht : t ∈ Ioo (0:ℝ) 1) (hs : s ∈ Ioo (0:ℝ) 1)
    (ha : h.left.curve t = a) (hb : h.right.curve s = b) :
    let G := tcLimitDensity (limitCouplingCoeff x (1-1/(j:ℝ))) (limitPhase x (1-1/(j:ℝ)))
      (q + 1/(j:ℝ)) q L a b (unitTangent h.left.curve t) (unitTangent h.right.curve s)
    Integrable G ∧ (∫ y, G y) = (d:ℂ)/40 := by
  obtain ⟨hα,hA⟩ := h.left.tc_tangent_data hg ht ha
  obtain ⟨hγ,hB⟩ := h.right.tc_tangent_data hg hs hb
  have he := tc_limit_density_evaluation (limitCouplingCoeff x (1-1/(j:ℝ)))
    _ _ _ L _ _ _ _ hα hγ hA hB
  exact ⟨he.1,he.2.trans (congrArg (fun c : ℂ => c/40) h.value)⟩

theorem MovingSignData.tc_limit_integral [Palette] (h : MovingSignData x q L j u v m f a b z w d)
    (hg : AnalyticOnNhd ℂ (limitPhase x (1-1/(j:ℝ))) (ball 0 1))
    (ht : t ∈ Ioo (0:ℝ) 1) (hs : s ∈ Ioo (0:ℝ) 1)
    (ha : h.left.curve t = a) (hb : h.right.curve s = b) :
    (∫ y, tcLimitDensity (limitCouplingCoeff x (1-1/(j:ℝ))) (limitPhase x (1-1/(j:ℝ)))
      (q + 1/(j:ℝ)) q L a b (unitTangent h.left.curve t) (unitTangent h.right.curve s) y) =
      (d:ℂ)/40 :=
  (h.tc_limit_evaluation hg ht hs ha hb).2

end Hopkins
