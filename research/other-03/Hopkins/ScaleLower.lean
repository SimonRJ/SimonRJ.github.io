import Hopkins.LeadingScale

/-!
# Exponential lower bound for the explicitly normalized saddle scale

This estimate permits comparison with errors that are negligible
relative to every fixed negative exponential in the retained rank.
-/
noncomputable section
namespace Hopkins
open Filter Topology Real

variable {x : ℕ → ℝ} {m : ℕ → ℕ} {f : ℕ → ℕ → ℕ}

theorem moving_cost_at_node [Palette] (q : ℕ) (hq : 1 ≤ q) (L : ℕ) (hL : 3 ≤ L)
    (j : ℕ) (hj : 2 ≤ j) (hm : StrictMono m)
    (hf : ProfileLimit (stretch OPAC038.Limit.alpha) x m f)
    {p : ℕ → ℝ} {y : ℝ} (hp : Tendsto p atTop (𝓝 y))
    {z : ℕ → ℂ} {a : ℂ} (hz : Tendsto z atTop (𝓝 a)) (ha : ‖a‖ < 1) (hn : a ≠ 0) :
    Tendsto (fun i => cost (movingPhase q L j m f i) (p i) (z i)) atTop
      (𝓝 (cost (limitPhase x (1-1/(j:ℝ))) y a)) := by
  have hj' : (1:ℝ) < j := Nat.one_lt_cast.mpr hj
  have hγ := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hj')).mpr hj')
  have hd := phase_deriv_at_limit (r := fun i => (paperRank q L j (m i) : ℝ)) hf hγ
    ((paper_layout_scale q hq L hL j hj).comp hm.tendsto_atTop) 0 hz ha
  simp only [iteratedDeriv_zero] at hd
  exact (Complex.continuous_re.continuousAt.tendsto.comp hd).sub
    (hp.mul (hz.norm.log (norm_ne_zero_iff.mpr hn)))

theorem leadingCost_limit [Palette] {q L j : ℕ} (hq : 1 ≤ q) (hL : 3 ≤ L)
    (hj : 2 ≤ j) (hm : StrictMono m)
    (hf : ProfileLimit (stretch OPAC038.Limit.alpha) x m f)
    {u v : ℝ} {a b : ℂ} {z w : ℕ → ℂ} {d : ℝ}
    (h : MovingSignData x q L j u v m f a b z w d) :
    Tendsto (fun i => leadingCost q L j (m i) (f i) (z i) (w i)) atTop
      (𝓝 (2 * cost (limitPhase x (1-1/(j:ℝ))) (q + 1/(j:ℝ)) a +
        6 * cost (limitPhase x (1-1/(j:ℝ))) q b)) := by
  have ha : a ≠ 0 := by
    have hh := h.left.data.2.1
    rintro rfl
    simp at hh
  have hb : b ≠ 0 := by
    have hh := h.right.data.2.1
    rintro rfl
    simp at hh
  obtain ⟨hr,hr'⟩ := paper_layout_ratios q hq L hL j hj
  have hu := moving_cost_at_node q hq L hL j hj hm hf (hr.comp hm.tendsto_atTop)
    h.leftLim h.left.data.1 ha
  have hv := moving_cost_at_node q hq L hL j hj hm hf (hr'.comp hm.tendsto_atTop)
    h.rightLim h.right.data.1 hb
  exact (hu.const_mul 2).add (hv.const_mul 6)

/-- The polynomial loss r⁻¹⁰ is absorbed directly. This does not use
the eventual growth of the total degree of the two appended clusters. -/
theorem positive_scale_lower {r A B c : ℝ} (hr : 1 ≤ r) (hc : 0 < c) (hA : A ≤ B)
    (d : ℕ) :
    exp (- (|Real.log c| + 10 + |A|) * r) ≤ c * r ^ d / r ^ 10 * exp (r * B) := by
  have hr' := zero_lt_one.trans_le hr
  have ha : -|Real.log c| * r ≤ Real.log c :=
    (mul_le_mul_of_nonpos_left hr (neg_nonpos.mpr (abs_nonneg (Real.log c)))).trans
      (by rw [mul_one]; exact neg_abs_le _)
  have hb := mul_le_mul_of_nonneg_left ((neg_abs_le A).trans hA) hr'.le
  have hl := Real.log_le_sub_one_of_pos hr'
  have he : - (|Real.log c| + 10 + |A|) * r + 10 * Real.log r ≤ Real.log c + r * B := by
    linarith only [ha,hb,hl]
  rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos hr' 10)]
  have ht := Real.exp_le_exp.mpr he
  rw [Real.exp_add,Real.exp_add,Real.exp_log hc,
    show 10 * Real.log r = (↑(10:ℕ) : ℝ) * Real.log r by norm_num,
    Real.exp_nat_mul, Real.exp_log hr'] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hc.le (one_le_pow₀ hr)) (Real.exp_pos _).le)

/-- A fixed constant works on all sufficiently late indices of the sequence. -/
theorem leadingScale_lower [Palette] {q L j : ℕ} (hq : 1 ≤ q) (hL : 3 ≤ L)
    (hj : 2 ≤ j) (hm : StrictMono m)
    (hf : ProfileLimit (stretch OPAC038.Limit.alpha) x m f)
    {u v : ℝ} {a b : ℂ} {z w : ℕ → ℂ} {d : ℝ}
    (h : MovingSignData x q L j u v m f a b z w d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
      exp (-C * paperRank q L j (m i)) ≤ leadingScale q L j (m i) (f i) (z i) (w i) := by
  let A := 2 * cost (limitPhase x (1-1/(j:ℝ))) (q + 1/(j:ℝ)) a +
    6 * cost (limitPhase x (1-1/(j:ℝ))) q b
  have he := (leadingCost_limit hq hL hj hm hf h).eventually_const_lt
    (sub_lt_self A zero_lt_one)
  have ht := ((paper_layout_rank_grows q hq L hL j hj).comp hm.tendsto_atTop).eventually
    (eventually_ge_atTop 1)
  refine ⟨|Real.log twoSixGaussian| + 10 + |A-1|,by positivity,?_⟩
  filter_upwards [he,ht] with i hi hn
  exact positive_scale_lower (Nat.one_le_cast.mpr hn) twoSixGaussian_pos hi.le _

end Hopkins
