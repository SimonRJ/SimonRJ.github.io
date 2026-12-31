import Hopkins.EdgeBounds

/-!
# From tail fluctuations to a strict gap at a real boundary point

Restore the omitted low indices and pass to the limit in the same
dyadic block order as in the definition of the boundary extension.
The omitted indices are small by the normalized coordinate bound.
-/
noncomputable section
namespace Hopkins
open Filter Topology Metric Finset

private def edgePoint (η : ℝ) (m : ℕ) : ℝ := η * (1 - 1 / (m:ℝ)^2)

private theorem edgePoint_inside {η : ℝ} (hη : |η| = 1) {m : ℕ} (hm : 0 < m) :
    ‖(edgePoint η m : ℂ)‖ < 1 := by
  have hp : (1:ℝ) ≤ (m:ℝ)^2 := one_le_pow₀ (Nat.one_le_cast.mpr hm)
  have hn : 1 / (m:ℝ)^2 ≤ 1 := (one_div_le_one_div_of_le zero_lt_one hp).trans_eq (by simp)
  rw [Complex.norm_real,Real.norm_eq_abs,edgePoint,abs_mul,hη,one_mul,
    abs_of_nonneg (sub_nonneg.mpr hn)]
  exact sub_lt_self _ (one_div_pos.mpr (zero_lt_one.trans_le hp))

private theorem real_blocks [Palette] (ω : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    (∑ j ∈ range N, randomBlock ω (2^j) (x:ℂ)).re =
      ∑ k ∈ range ((2^N)^4), limitCoeff (exponentialX ω) 1 k * x^k := by
  rw [partial_blocks,Complex.re_sum]
  exact sum_congr rfl fun k _ => by
    rw [← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]

theorem edge_full_tendsto [Palette] {ω : ℕ → ℝ} (hb : BlockControl ω) {η : ℝ}
    (hη : |η| = 1) {m : ℕ} (hm : 0 < m) :
    Tendsto (fun N : ℕ => ∑ k ∈ range ((2^N)^4),
      edgeWeight η m k * (exponentialX ω k - 1)) atTop
      (𝓝 ((m:ℝ)*((boundarySeries ω ((η * (1 - 1/(m:ℝ)^2):ℝ) : ℂ)).re -
        (boundarySeries ω (η:ℂ)).re))) := by
  have hη' : (η:ℂ) ∈ closedBall (0:ℂ) 1 := by
    rw [mem_closedBall_zero_iff,Complex.norm_real,Real.norm_eq_abs,hη]
  have hi := mem_closedBall_zero_iff.mpr (edgePoint_inside hη hm).le
  have h₁ := Complex.continuous_re.continuousAt.tendsto.comp ((block_uniform hb).tendsto_at hi)
  have h₂ := Complex.continuous_re.continuousAt.tendsto.comp ((block_uniform hb).tendsto_at hη')
  apply ((h₁.sub h₂).const_mul (m:ℝ)).congr'
  filter_upwards with N
  simp only [Function.comp_apply,real_blocks,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  by_cases hk : k = 0
  · simp [hk,limitCoeff,edgeWeight]
  · rw [limitCoeff,if_neg hk,div_one,edgePoint,mul_pow,edgeWeight]
    ring

private theorem edge_prefix_small [Palette] {ω : ℕ → ℝ} (hω : BoundedX ω) {η : ℝ}
    (hη : |η| = 1) :
    ∀ᶠ t : ℕ in atTop,
      |∑ k ∈ range t, edgeWeight η (t^4) k * (exponentialX ω k - 1)| < edgeStep/2 := by
  obtain ⟨C,hC⟩ := hω
  have lim : Tendsto (fun t : ℕ => (|C|+1)/(t:ℝ)^2) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).const_div_atTop _
  filter_upwards [eventually_gt_atTop (0:ℕ),lim.eventually_lt_const (half_pos edgeStep_pos)]
    with t ht hlim
  apply lt_of_le_of_lt _ hlim
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _k ∈ range t, 1/((t^4:ℕ):ℝ) * ((|C|+1) * t) := by
      apply sum_le_sum
      intro k hk
      by_cases hk' : k = 0
      · simp only [hk',edgeWeight,Nat.cast_zero,div_zero,zero_mul,abs_zero]
        positivity
      have hkt : (k:ℝ) ≤ t := by exact_mod_cast (mem_range.mp hk).le
      have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk')
      have hu : |exponentialX ω k| ≤ |C| * k := by
        have h := (hC k).trans (le_abs_self C)
        rwa [Real.norm_eq_abs,abs_div,abs_of_pos hp,div_le_iff₀ hp] at h
      rw [abs_mul]
      apply mul_le_mul (edge_bound hη (pow_pos ht _) _) _ (abs_nonneg _) (by positivity)
      apply (abs_sub _ _).trans
      rw [abs_one,add_mul,one_mul]
      exact add_le_add (hu.trans (mul_le_mul_of_nonneg_left hkt (abs_nonneg _)))
        (Nat.one_le_cast.mpr ht)
    _ = _ := by
      rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow]
      field_simp
      ring

theorem endpoint_gap [Palette] {ω : ℕ → ℝ} (hω : BoundedX ω) (hb : BlockControl ω) {η : ℝ}
    (hη : |η| = 1) (he : ω ∈ edgeEvent η) :
    ∃ z : ℂ, ‖z‖ < 1 ∧ (boundarySeries ω (η:ℂ)).re <
      (limitPhase (exponentialX ω) 1 z).re := by
  change ∃ᶠ t in atTop, ∃ᶠ N in atTop, edgeStep < edgeSum η t N ω at he
  obtain ⟨t,ht,hp,hsmall⟩ := (he.and_eventually
    ((eventually_gt_atTop 0).and (edge_prefix_small hω hη))).exists
  have htend : Tendsto (fun N : ℕ => (2^N:ℕ)^4) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_self_pow (by decide : 4 ≠ 0) _)
      (Nat.tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 2))
  have hf : ∃ᶠ N in atTop, edgeStep/2 ≤
      ∑ k ∈ range ((2^N)^4), edgeWeight η (t^4) k * (exponentialX ω k - 1) := by
    apply (ht.and_eventually (htend.eventually (eventually_ge_atTop t))).mono
    rintro N ⟨hs,hn⟩
    unfold edgeSum at hs
    rw [← sum_range_add_sum_Ico _ hn]
    linarith only [hs,(abs_lt.mp hsmall).1]
  have hm := pow_pos hp 4
  have h := ge_of_tendsto_of_frequently (edge_full_tendsto hb hη hm) hf
  have hpos := lt_of_lt_of_le (half_pos edgeStep_pos) h
  have hi := edgePoint_inside hη hm
  refine ⟨_,hi,?_⟩
  rw [← boundary_inside hω hb hi]
  exact sub_pos.mp (pos_of_mul_pos_right hpos (Nat.cast_nonneg _))

end Hopkins
