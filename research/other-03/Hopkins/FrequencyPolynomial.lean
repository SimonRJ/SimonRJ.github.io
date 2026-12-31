import Hopkins.FrequencyDecay
import Mathlib.Algebra.Polynomial.Roots

/-!
# Simultaneous lower bounds for exponential polynomials

For a nonzero coefficient vector, both evaluations are nonzero except at
finitely many times. Joint continuity and compactness of the unit sphere
give a common positive lower bound for the interval length and both values.
-/
namespace Hopkins
open Filter Topology Set Polynomial
noncomputable section

def freqPoly (v : Fin 40 → ℝ) (x : ℝ) : ℝ := ∑ j, v j * (x^(j.val+1)-1)

private theorem freqPoly_finite {v : Fin 40 → ℝ} (hv : ‖v‖ = 1) :
    {x : ℝ | freqPoly v x = 0}.Finite := by
  let p : ℝ[X] := ∑ j, C (v j) * (X^(j.val+1)-1)
  have hp : p ≠ 0 := by
    intro h
    have hv0 : v = 0 := by
      funext j
      have he := congrArg (fun q : ℝ[X] => q.coeff (j.val+1)) h
      dsimp only [p] at he
      rw [finset_sum_coeff, Finset.sum_eq_single j] at he
      · simpa [coeff_C_mul, coeff_X_pow, coeff_one] using he
      · intro i _ hij
        have hn : j.val ≠ i.val := fun hji => hij (Fin.ext hji.symm)
        simp [coeff_C_mul, coeff_X_pow, coeff_one, hn]
      · simp
    simp [hv0] at hv
  refine (finite_setOf_isRoot hp).subset ?_
  intro x hx
  change eval x p = 0
  simpa [p, eval_finset_sum, freqPoly] using (show freqPoly v x = 0 from hx)

private def freqPair (p : (Fin 40 → ℝ) × ℝ) : ℝ :=
  min |freqPoly p.1 (Real.exp (-p.2/655360))|
    |freqPoly p.1 (Real.exp (-(2*p.2)/655360))|

private theorem freqPair_continuous : Continuous freqPair := by
  unfold freqPair freqPoly
  fun_prop

private theorem freqPair_pos {v : Fin 40 → ℝ} (hv : ‖v‖ = 1) :
    ∃ t ∈ Ioo (1 : ℝ) 2, 0 < freqPair (v,t) := by
  have hs := freqPoly_finite hv
  have hi : Function.Injective (fun t : ℝ => Real.exp (-t/655360)) := by
    intro x y h
    have h' := Real.exp_injective h
    linarith only [h']
  have hj : Function.Injective (fun t : ℝ => Real.exp (-(2*t)/655360)) := by
    intro x y h
    have h' := Real.exp_injective h
    linarith only [h']
  by_contra h
  apply Ioo_infinite (show (1 : ℝ) < 2 by norm_num)
  refine ((hs.preimage hi.injOn).union (hs.preimage hj.injOn)).subset ?_
  intro t ht
  by_contra hh
  exact h ⟨t, ht, lt_min (abs_pos.mpr (fun h₁ => hh (Or.inl h₁)))
    (abs_pos.mpr (fun h₂ => hh (Or.inr h₂)))⟩

private def freqGood (c : ℝ) (v : Fin 40 → ℝ) : Prop :=
  ∃ a b : ℝ, 1 < a ∧ b < 2 ∧ c ≤ b-a ∧ ∀ t ∈ Icc a b, c ≤ freqPair (v,t)

private theorem freq_unit_interval :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Fin 40 → ℝ, ‖v‖ = 1 → freqGood c v := by
  by_contra hn
  let u (n : ℕ) := 1 / ((n : ℝ) + 1)
  have bad (n : ℕ) : ∃ v : Fin 40 → ℝ, ‖v‖ = 1 ∧ ¬ freqGood (u n) v := by
    by_contra! hc
    exact hn ⟨u n, by unfold u; positivity, hc⟩
  choose v hv hb using bad
  obtain ⟨w, hw, φ, hφ, hlim⟩ :=
    (isCompact_sphere (0 : Fin 40 → ℝ) 1).tendsto_subseq
      (x := v) (fun n => mem_sphere_zero_iff_norm.mpr (hv n))
  obtain ⟨t, ht, hp⟩ := freqPair_pos (mem_sphere_zero_iff_norm.mp hw)
  let d := freqPair (w,t) / 2
  have hnh : {p | d < freqPair p} ∈ 𝓝 (w,t) :=
    (isOpen_lt continuous_const freqPair_continuous).mem_nhds (half_lt_self hp)
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hnh
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp hV
  have hu : Tendsto (u ∘ φ) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  obtain ⟨n, hUn, hd, hεn, hn₂⟩ := ((hlim.eventually hU).and
    ((hu.eventually (gt_mem_nhds (half_pos hp))).and
      ((hu.eventually (gt_mem_nhds hε)).and
        (hu.eventually (gt_mem_nhds (sub_pos.mpr ht.2)))))).exists
  change u (φ n) < 2 - t at hn₂
  change u (φ n) < ε at hεn
  apply hb (φ n)
  refine ⟨t, t + u (φ n), ht.1, by linarith only [hn₂], by linarith, ?_⟩
  intro s hs
  have hsV : s ∈ V := by
    apply he
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
    linarith only [hs.2, hεn]
  exact le_trans hd.le (show d < freqPair (v (φ n),s) from hUV ⟨hUn, hsV⟩).le

theorem frequency_interval :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Fin 40 → ℝ, 1 ≤ ‖v‖ →
      ∃ a b : ℝ, 1 < a ∧ b < 2 ∧ c ≤ b-a ∧
        ∀ t ∈ Set.Icc a b, c ≤ |freqPoly v (Real.exp (-t/655360))| ∧
          c ≤ |freqPoly v (Real.exp (-(2*t)/655360))| := by
  obtain ⟨c, hc, h⟩ := freq_unit_interval
  refine ⟨c, hc, ?_⟩
  intro v hv
  have hvp := zero_lt_one.trans_le hv
  let w := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := by
    unfold w
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hvp.ne']
  have hle (x : ℝ) : |freqPoly w x| ≤ |freqPoly v x| := by
    have he : freqPoly v x = ‖v‖ * freqPoly w x := by
      unfold freqPoly w
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hvp.ne', one_mul]
    rw [he, abs_mul, abs_of_nonneg (norm_nonneg _)]
    exact le_mul_of_one_le_left (abs_nonneg _) hv
  obtain ⟨a, b, ha, hb, hab, hu⟩ := h w hw
  refine ⟨a, b, ha, hb, hab, ?_⟩
  intro t ht
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp (hu t ht)
  exact ⟨h₁.trans (hle _),h₂.trans (hle _)⟩

end
end Hopkins
