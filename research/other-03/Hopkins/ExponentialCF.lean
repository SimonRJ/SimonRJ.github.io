import Hopkins.ExponentialMGF

/-!
# Characteristic functions of random phase increments

The complex power integral gives the characteristic function of a
centered mean-one exponential. Independent factors control the transform
of an arbitrary almost surely convergent weighted sum by any fixed
finite collection of its coefficients.
-/
noncomputable section
namespace Hopkins
open Set MeasureTheory Filter Topology Complex

def phaseFactor (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * I)

theorem norm_phaseFactor (x : ℝ) : ‖phaseFactor x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I x
/-- Product integral for finitely many independent coordinates. -/
theorem model_integral_prod_complex (s : Finset ℕ) (f : ℕ → ℝ → ℂ) (hf : ∀ k, Measurable (f k)) :
    (∫ ω, ∏ k ∈ s, f k (ω k) ∂model) = ∏ k ∈ s, ∫ u, f k u ∂uniform01 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    let H := fun (ω : ℕ → ℝ) => ∏ i ∈ insert k s, f i (ω i)
    let J := fun (ω : ℕ → ℝ) => ∏ i ∈ s, f i (ω i)
    have mh : Measurable H :=
      Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
    have he (p : (ℕ → ℝ) × ℝ) : H (resample k p) = J p.1 * f k p.2 := by
      unfold H J resample
      rw [Finset.prod_insert hk,Function.update_self,mul_comm]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      rw [Function.update_of_ne (show i ≠ k from fun h => hk (h ▸ hi))]
    change (∫ ω, H ω ∂model) = _
    rw [← resample_map k,integral_map (measurable_resample k).aemeasurable
      mh.aestronglyMeasurable]
    simp_rw [he]
    rw [integral_prod_mul, Finset.prod_insert hk, ← ih, mul_comm]


theorem expQuantile_cf (x : ℝ) :
    (∫ u, phaseFactor (x * (expQuantile u - 1)) ∂uniform01) =
      phaseFactor (-x) / (1 - (x:ℂ) * I) := by
  let a := -((x:ℂ) * I)
  have ha : a.re = 0 := by simp [a]
  have ha' : a + 1 ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp [ha] at hr
  have he : (fun u => phaseFactor (x * (expQuantile u - 1))) =ᵐ[uniform01]
      (fun u : ℝ => phaseFactor (-x) * (u:ℂ)^a) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with u hu
    change 0 < u ∧ u ≤ 1 at hu
    rw [expQuantile, if_pos hu, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.1.ne'),
      ← Complex.ofReal_log hu.1.le,phaseFactor,phaseFactor,← Complex.exp_add]
    congr 1
    unfold a
    push_cast
    ring
  rw [integral_congr_ae he, integral_const_mul, uniform01,
    ← intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1),
    integral_cpow (Or.inl (show -1 < a.re by linarith)), Complex.ofReal_one,Complex.ofReal_zero,
    Complex.one_cpow, Complex.zero_cpow ha', sub_zero]
  rw [show a + 1 = 1 - (x:ℂ) * I by unfold a; ring, ← mul_div_assoc,mul_one]

theorem norm_expQuantile_cf (x : ℝ) :
    ‖∫ u, phaseFactor (x * (expQuantile u - 1)) ∂uniform01‖ =
      1 / Real.sqrt (1+x^2) := by
  rw [expQuantile_cf,norm_div,norm_phaseFactor, Complex.norm_def, Complex.normSq_apply]
  simp [pow_two]

theorem base_cf_norm (s : Finset ℕ) (a : ℕ → ℝ) :
    ‖∫ ω, phaseFactor (∑ k ∈ s, a k * (baseX ω k - 1)) ∂model‖ =
      ∏ k ∈ s, 1 / Real.sqrt (1+(a k)^2) := by
  let f (k : ℕ) (u : ℝ) := phaseFactor (a k * (expQuantile u - 1))
  have hf (k : ℕ) : Measurable (f k) :=
    ((((measurable_expQuantile.sub_const 1).const_mul _).complex_ofReal).mul_const _).cexp
  have he (ω : ℕ → ℝ) : phaseFactor (∑ k ∈ s, a k * (baseX ω k - 1)) =
      ∏ k ∈ s, f k (ω k) := by
    simp only [f,phaseFactor, Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum,baseX]
  simp_rw [he]
  rw [model_integral_prod_complex s f hf, norm_prod]
  exact Finset.prod_congr rfl fun k _ => norm_expQuantile_cf (a k)

/-- Any subset of the independent factors bounds the whole product. -/
theorem base_cf_subset {s t : Finset ℕ} (hst : s ⊆ t) (a : ℕ → ℝ) :
    ‖∫ ω, phaseFactor (∑ k ∈ t, a k * (baseX ω k - 1)) ∂model‖ ≤
      ∏ k ∈ s, 1 / Real.sqrt (1+(a k)^2) := by
  let f (k : ℕ) := 1 / Real.sqrt (1+(a k)^2)
  have hp (k : ℕ) : 0 ≤ f k := by unfold f; positivity
  have hu (k : ℕ) : f k ≤ 1 := by
    have h := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg (a k)))
    simpa only [div_one] using one_div_le_one_div_of_le zero_lt_one h
  rw [base_cf_norm, ← Finset.prod_sdiff (f := f) hst]
  exact mul_le_of_le_one_left (Finset.prod_nonneg fun i _ => hp i)
    (Finset.prod_le_one (fun i _ => hp i) (fun i _ => hu i))

/-- One exponential coordinate for each part size already bounds the whole product. -/
theorem weighted_cf_subset [Palette] {s t : Finset ℕ} (hst : s ⊆ t) (a : ℕ → ℝ) :
    ‖∫ ω, phaseFactor (∑ k ∈ t, a k * (exponentialX ω k - 1)) ∂model‖ ≤
      ∏ k ∈ s, 1 / Real.sqrt (1+(a k/pal)^2) := by
  simp_rw [flatX_weighted]
  have z : 0 ∈ Finset.range pal := Finset.mem_range.mpr pal_pos
  have sub : s.image (fun k => pal*k) ⊆ flatX t := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_image.mpr ⟨(k,0),Finset.mem_product.mpr ⟨hst hk,z⟩,rfl⟩
  refine (base_cf_subset sub (spreadW a)).trans (le_of_eq ?_)
  rw [Finset.prod_image fun x _ y _ h => Nat.eq_of_mul_eq_mul_left pal_pos h]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [show spreadW a (pal*k) = a k/pal from spreadW_at a k z]

/-- Only almost sure convergence of the real partial sums is needed.
The characteristic functions are dominated by the integrable constant one. -/
theorem weighted_cf_tendsto [Palette] (S : ℕ → Finset ℕ) (a : ℕ → ℝ) {Y : (ℕ → ℝ) → ℝ}
    (hy : ∀ᵐ ω ∂model,
      Tendsto (fun n => ∑ k ∈ S n, a k * (exponentialX ω k - 1)) atTop (𝓝 (Y ω))) :
    Tendsto (fun n => ∫ ω, phaseFactor (∑ k ∈ S n, a k * (exponentialX ω k - 1)) ∂model)
      atTop (𝓝 (∫ ω, phaseFactor (Y ω) ∂model)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · intro n
    have hm : Measurable (fun ω => ∑ k ∈ S n, a k * (exponentialX ω k - 1)) :=
      Finset.measurable_sum _ fun k _ => ((measurable_exponentialX k).sub_const 1).const_mul _
    exact (hm.complex_ofReal.mul_const I).cexp.aestronglyMeasurable
  · exact integrable_const _
  · exact fun _ => Eventually.of_forall fun _ => (norm_phaseFactor _).le
  · filter_upwards [hy] with ω hω
    exact (hω.ofReal.mul_const I).cexp

/-- A finite set of witness coefficients suffices even when all remaining
terms of the convergent series are retained. -/
theorem weighted_cf_limit_bound [Palette] (s : Finset ℕ) (a : ℕ → ℝ) {Y : (ℕ → ℝ) → ℝ}
    (hy : ∀ᵐ ω ∂model,
      Tendsto (fun n => ∑ k ∈ Finset.range n, a k * (exponentialX ω k - 1))
        atTop (𝓝 (Y ω))) :
    ‖∫ ω, phaseFactor (Y ω) ∂model‖ ≤ ∏ k ∈ s, 1 / Real.sqrt (1+(a k/pal)^2) := by
  have he : ∀ᶠ n in atTop, ∀ k ∈ s, k ∈ Finset.range n :=
    s.eventually_all.mpr fun k _ => (eventually_gt_atTop k).mono fun _ h => Finset.mem_range.mpr h
  apply le_of_tendsto (weighted_cf_tendsto Finset.range a hy).norm
  filter_upwards [he] with n hn
  exact weighted_cf_subset (s := s) (t := Finset.range n) (fun k hk => hn k hk) a

/-- Quantitative bound for many large coefficients. -/
theorem weighted_cf_decay [Palette] (s : Finset ℕ) (a : ℕ → ℝ) {Y : (ℕ → ℝ) → ℝ}
    (hy : ∀ᵐ ω ∂model,
      Tendsto (fun n => ∑ k ∈ Finset.range n, a k * (exponentialX ω k - 1))
        atTop (𝓝 (Y ω)))
    {b : ℝ} (hb : 0 ≤ b) (hs : ∀ k ∈ s, b ≤ |a k|) :
    ‖∫ ω, phaseFactor (Y ω) ∂model‖ ≤ (1 / Real.sqrt (1+(b/pal)^2)) ^ s.card := by
  apply (weighted_cf_limit_bound s a hy).trans
  rw [← Finset.prod_const]
  apply Finset.prod_le_prod (fun _ _ => by positivity)
  intro k hk
  have p := pal_real
  have h := pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (hs k hk) p.le) 2
  rw [← abs_of_pos p,← abs_div,sq_abs,abs_of_pos p] at h
  exact one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt (add_le_add_left h 1))

end Hopkins
