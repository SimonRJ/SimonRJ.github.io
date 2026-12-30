import Hopkins.CenteredIntegral

/-!
# A division-free estimate on small tail circles

The tail radii may depend on the core nodes. Shrinking them costs only
the explicit reciprocal power of the tail degree. The perturbed core
power products are kept intact so no inverse trace enters the bound.
-/
noncomputable section
namespace Hopkins
open Finset MeasureTheory OPAC038

variable {r : ℕ} {ρ : ℝ}

private theorem tc_target_radius (H : List ℕ) (w : Fin r → ℂˣ)
    (hl : H.length = r) (hw : ∀ i, ‖(w i:ℂ)‖ = ρ) :
    ‖targetProduct H w‖ = (ρ^H.sum)⁻¹ := by
  have ht : (∑ i : Fin r, H[i.val]?.getD 0) = H.sum := by
    subst r
    rw [← List.sum_ofFn]
    have e : (fun i : Fin H.length => H[i.val]?.getD 0) = H.get := by
      funext i
      simp [List.getElem?_eq_getElem i.isLt]
    rw [e,List.ofFn_get]
  simp only [targetProduct,Character.target,Int.ofNat_eq_coe,zpow_neg,zpow_natCast,norm_prod,
    norm_inv,norm_pow,hw,prod_inv_distrib,prod_pow_eq_pow_sum,ht]

private theorem tc_weyl_radius (w : Fin 8 → ℂˣ) (hρ : 0 < ρ) (hw : ∀ i, ‖(w i:ℂ)‖ = ρ) :
    ‖weylProduct w‖ ≤ 2^28 := by
  have h (j : ℕ) (hj : j < 8) : ‖coord w j‖ = ρ := by
    rw [coord,dif_pos hj,hw]
  unfold weylProduct
  simp only [norm_prod]
  calc
    _ ≤ ∏ j ∈ range 8, (2:ℝ)^j := by
      refine prod_le_prod (fun _ _ => prod_nonneg fun _ _ => norm_nonneg _) ?_
      intro j hj
      have hj' := mem_range.mp hj
      have hle (i : ℕ) (hi : i ∈ range j) : ‖1-coord w j/coord w i‖ ≤ 2 := by
        apply (norm_sub_le _ _).trans
        rw [norm_one,norm_div,h j hj',h i ((mem_range.mp hi).trans hj'),div_self hρ.ne']
        norm_num
      simpa using prod_le_prod (fun _ _ => norm_nonneg _) hle
    _ = _ := by rw [prod_pow_eq_pow_sum]; norm_num [sum_range_succ]

private theorem tc_cross_radius (z : Fin r → ℂˣ) (w : Fin 8 → ℂˣ)
    (hz : ∀ i, ‖(z i:ℂ)⁻¹‖ ≤ 2) (hw : ∀ i, ‖(w i:ℂ)‖ = ρ) :
    ‖crossProduct z w‖ ≤ (1+ρ*2)^(8*r) := by
  have hle (j : Fin 8) (i : Fin r) : ‖1-(w j:ℂ)/(z i:ℂ)‖ ≤ 1+ρ*2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_one,div_eq_mul_inv,norm_mul,← hw j]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hz _) (norm_nonneg _))
  simp only [crossProduct,norm_prod]
  have ht := prod_le_prod (s := univ) (fun _ _ => prod_nonneg fun _ _ => norm_nonneg _)
    (fun (j : Fin 8) _ => prod_le_prod (s := univ)
      (fun _ _ => norm_nonneg _) (fun i _ => hle j i))
  simpa only [prod_const,card_univ,Fintype.card_fin,← pow_mul,Nat.mul_comm r 8] using ht

private theorem tc_tail_power (w : Fin 8 → ℂˣ) (hw : ∀ i, ‖(w i:ℂ)‖ = ρ) (k : ℕ) :
    ‖tracePower w k‖ ≤ 8*ρ^k := by
  unfold tracePower
  apply (norm_sum_le _ _).trans_eq
  simp [norm_pow, hw]

private def tcTailRest (t₁ t₂ L n : ℕ) (f : ℕ → ℕ)
    (z : Fin r → ℂˣ) (w : Fin 8 → ℂˣ) : ℂ :=
  (targetProduct (tail t₁ t₂ L) w * weylProduct w) * crossProduct z w *
    ∏ k ∈ range n, (tracePower z (k+1) + tracePower w (k+1)) ^ f (k+1)

private theorem tc_tail_separate (H : List ℕ) (t₁ t₂ L n : ℕ) (f : ℕ → ℕ)
    (z : Fin r → ℂˣ) (w : Fin 8 → ℂˣ) (hl : H.length = r) :
    eightKernel H t₁ t₂ L n f z w =
      targetProduct H z * weylProduct z * tcTailRest t₁ t₂ L n f z w := by
  rw [eightKernel_split _ _ _ _ _ _ _ _ hl,tcTailRest]
  simp only [mul_assoc]

private theorem tc_tail_bound (t₁ t₂ L n : ℕ) (f : ℕ → ℕ)
    (z : Fin r → ℂˣ) (w : Fin 8 → ℂˣ) (hL : 3 ≤ L)
    (hρ : 0 < ρ) (hz : ∀ i, ‖(z i:ℂ)⁻¹‖ ≤ 2) (hw : ∀ i, ‖(w i:ℂ)‖ = ρ) :
    ‖tcTailRest t₁ t₂ L n f z w‖ ≤
      (ρ ^ tailDegree t₁ t₂ L)⁻¹ * 2^28 * (1+ρ*2)^(8*r) *
        ∏ k ∈ range n, (‖tracePower z (k+1)‖ + 8*ρ^(k+1))^(f (k+1)) := by
  rw [tcTailRest,norm_mul,norm_mul,norm_mul,tc_target_radius _ _ (tail_length _ _ _) hw,
    tail_sum _ _ hL,norm_prod]
  refine mul_le_mul (mul_le_mul
    (mul_le_mul_of_nonneg_left (tc_weyl_radius w hρ hw) (by positivity))
    (tc_cross_radius z w hz hw) (norm_nonneg _) (by positivity))
    (prod_le_prod (fun _ _ => norm_nonneg _) ?_) (prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
  intro k _
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans
    (add_le_add le_rfl (tc_tail_power w hw _))) _

private theorem tc_tail_mul (u : ℂ) (t₁ t₂ L n : ℕ) (f : ℕ → ℕ)
    (z : Fin r → ℂˣ) (w : Fin 8 → ℂˣ) (hL : 3 ≤ L)
    (hρ : 0 < ρ) (hz : ∀ i, ‖(z i:ℂ)⁻¹‖ ≤ 2) (hw : ∀ i, ‖(w i:ℂ)‖ = ρ) :
    ‖u * tcTailRest t₁ t₂ L n f z w‖ ≤
      ‖u‖ * (ρ ^ tailDegree t₁ t₂ L)⁻¹ * 2^28 * (1+ρ*2)^(8*r) *
        ∏ k ∈ range n, (‖tracePower z (k+1)‖ + 8*ρ^(k+1))^(f (k+1)) := by
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (tc_tail_bound _ _ _ _ _ _ _ hL hρ hz hw)
    (norm_nonneg u)).trans_eq (by simp only [mul_assoc])

theorem tc_many_kernel (H : List ℕ) (t₁ t₂ L n : ℕ) (f : ℕ → ℕ)
    (z : Fin r → ℂˣ) (w : Fin 8 → ℂˣ) (hl : H.length = r) (hL : 3 ≤ L)
    {ρ : ℝ} (hρ : 0 < ρ) (hz : ∀ i, ‖(z i:ℂ)⁻¹‖ ≤ 2) (hw : ∀ i, ‖(w i:ℂ)‖ = ρ) :
    ‖eightKernel H t₁ t₂ L n f z w‖ ≤
      ‖targetProduct H z * weylProduct z‖ * (ρ ^ tailDegree t₁ t₂ L)⁻¹ *
        2^28 * (1+ρ*2)^(8*r) * ∏ k ∈ range n, (‖tracePower z (k+1)‖ + 8*ρ^(k+1))^(f (k+1)) := by
  rw [tc_tail_separate _ _ _ _ _ _ _ _ hl]
  exact tc_tail_mul _ _ _ _ _ _ _ _ hL hρ hz hw


/-- The averaged core factor, without the power products. It is well
defined even when one or several active power sums vanish. -/
def coreWeyl (A : Layout) (z : Fin A.H.length → ℂˣ) : ℂ :=
  coreAvg A (fun y => targetProduct A.H y * weylProduct y) z

theorem symCore_eq_coreWeyl (A : Layout) (L n : ℕ) (f : ℕ → ℕ)
    (z : Fin A.H.length → ℂˣ) :
    symCore A L n f z =
      coreWeyl A z * corePowers n (omitOnes f (tailDegree A.first A.second L)) z := by
  simp only [symCore,coreWeyl,coreAvg,corePowers,tracePower_reindex,mul_assoc,Finset.sum_mul]

variable {g g' : ℂ → ℂ} {q₁ q₂ u v : ℝ} {a b : ℂ}
attribute [local instance] Real.fact_zero_lt_one
attribute [local instance] circleMeasure circleProb

private theorem tc_many_exact (ha : PeakWitness g q₁ u a) (hb : PeakWitness g' q₂ v b)
    (A : Layout) (L n : ℕ) (hn : 0 < n) (f : ℕ → ℕ) (z : Fin A.H.length → ℂˣ)
    (rad : Fin 8 → ℂˣ) :
    symPeak ha hb A L n f z = ∫ x, coreWeyl A z *
      tcTailRest A.first A.second L n f z (torusNodes (r := 7) rad x) ∂torusMeasure 7 := by
  have he (π : Equiv.Perm (Fin A.H.length)) :
      peakIntegral ha hb A L n f (z ∘ π) (fun _ => 1) =
        targetProduct A.H (z ∘ π) * weylProduct (z ∘ π) *
          ∫ x, tcTailRest A.first A.second L n f z (torusNodes (r := 7) rad x) ∂torusMeasure 7 := by
    rw [peakIntegral_as_unaveraged ha hb A L n hn f (z ∘ π) (fun _ => 1)
      (torus_moments (r:=7) rad),← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [one_mul,tc_tail_separate _ _ _ _ _ _ _ _ rfl]
    simp only [tcTailRest,tracePower_reindex,crossProduct_reindex]
  rw [integral_const_mul,symPeak,coreWeyl,coreAvg,coreAvg]
  simp only [he,Finset.sum_mul,mul_assoc]

/-- Bound the full inner integral on radius ρ, retaining the cancellations
of the core permutation average before taking any absolute values. -/
theorem tc_many_symPeak (ha : PeakWitness g q₁ u a) (hb : PeakWitness g' q₂ v b)
    (A : Layout) (L n : ℕ) (hn : 0 < n) (f : ℕ → ℕ) (z : Fin A.H.length → ℂˣ)
    (hL : 3 ≤ L) {ρ : ℝ} (hρ : 0 < ρ) (hz : ∀ i, ‖(z i:ℂ)⁻¹‖ ≤ 2) :
    ‖symPeak ha hb A L n f z‖ ≤
      ‖coreWeyl A z‖ * (ρ ^ tailDegree A.first A.second L)⁻¹ *
        2^28 * (1+ρ*2)^(8*A.H.length) * ∏ k ∈ range n,
          (‖tracePower z (k+1)‖ + 8*ρ^(k+1))^(f (k+1)) := by
  let rad := fun _ : Fin 8 => Units.mk0 (ρ:ℂ) (Complex.ofReal_ne_zero.mpr hρ.ne')
  have hw (x : RowTorus 7) (i : Fin 8) : ‖(torusNodes rad x i:ℂ)‖ = ρ := by
    rw [torusNodes,Units.val_mk0,norm_mul,fourier_one,Circle.norm_coe,mul_one]
    exact (Complex.norm_real _).trans (Real.norm_of_nonneg hρ.le)
  rw [tc_many_exact ha hb A L n hn f z rad]
  have hi := norm_integral_le_of_norm_le_const (μ := torusMeasure 7)
    (Filter.Eventually.of_forall fun x =>
      tc_tail_mul (coreWeyl A z) A.first A.second L n f z _ hL hρ hz (hw x))
  simpa only [Measure.real,measure_univ,ENNReal.toReal_one,mul_one] using hi

end Hopkins
