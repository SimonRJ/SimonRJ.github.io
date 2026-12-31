import Hopkins.TCMovingIntegral
import Hopkins.TCEndpoint

/-!
# The local saddle integral suffices for the tail estimate

Only the union of the fixed small peak boxes remains in this criterion.
The complex integral is divided by the positive leading scale. Its limit
is the signed real multiplier, while the absolute integral need only be
bounded after the same normalization.
-/

noncomputable section
namespace Hopkins
open Filter Topology Set MeasureTheory OPAC038 OPAC038.Singletons

private theorem tc_local_numeric {y p : ℂ} {A B C S d : ℝ}
    (hS : 0 < S) (hC : 1 ≤ C) (hB : (B+1)/(|d|/2) ≤ C)
    (hd : 0 < |d|) (hp : |d|/2 ≤ |p.re|) (he : d/|d| * |p.re| = p.re)
    (hn : ‖y/(S:ℂ) - (p.re:ℂ)‖ ≤ |d|/16) (ha : A/S ≤ B+1) :
    A ≤ C * (S*|p.re|) ∧ ‖y - ((d/|d| * (S*|p.re|):ℝ):ℂ)‖ ≤ S*|p.re|/8 := by
  have hS' := Complex.ofReal_ne_zero.mpr hS.ne'
  have hdp : 0 < |d|/2 := by linarith only [hd]
  constructor
  · have hh := (div_le_iff₀ hdp).mp hB
    have hh' := mul_le_mul_of_nonneg_left hp (zero_le_one.trans hC)
    refine ((div_le_iff₀ hS).mp ha).trans ?_
    have hbc := hh.trans hh'
    exact (mul_le_mul_of_nonneg_right hbc hS.le).trans_eq (by ring)
  rw [show d/|d| * (S*|p.re|) = S*p.re by rw [mul_left_comm,he],Complex.ofReal_mul,show y - (S:ℂ) * (p.re:ℂ) =
    (S:ℂ) * (y/(S:ℂ) - (p.re:ℂ)) by rw [mul_sub,mul_div_cancel₀ _ hS'],norm_mul,
    Complex.norm_real,Real.norm_of_nonneg hS.le]
  refine (mul_le_mul_of_nonneg_left hn hS.le).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hp hS.le]

def LocalTailEstimate [Palette] : Prop :=
  ∀ q ≥ 1, ∀ L ≥ 3, ∀ j ≥ 2, ∀ x : ℕ → ℝ, ∀ u v : ℝ,
    ∀ m : ℕ → ℕ, StrictMono m → ∀ f : ℕ → ℕ → ℕ,
      (∀ i, f i ∈ columns (m i)) → ProfileLimit (stretch Limit.alpha) x m f →
      ∀ (a b : ℂ) (z w : ℕ → ℂ) (d : ℝ) (h : MovingSignData x q L j u v m f a b z w d),
      ∀ t s ρ R D δ : ℝ, t ∈ Ioo (0:ℝ) 1 → s ∈ Ioo (0:ℝ) 1 → t ≠ 1-t → s ≠ 1-s →
        h.left.curve t = a → h.right.curve s = b →
        0 < ρ → ρ < 1 → 0 < R → 0 < D → 0 < δ → h.RegularContours t s ρ R D δ →
        ∃ ε B : ℝ, 0 < ε ∧
          Tendsto (fun i => (∫ y in tcBox t s ε, h.integrand i y ∂cubeMeasure 7) /
            (h.scale i:ℂ)) atTop (𝓝 (d:ℂ)) ∧
          ∀ᶠ i in atTop, (∫ y in tcBox t s ε, ‖h.integrand i y‖ ∂cubeMeasure 7) / h.scale i ≤ B

theorem tail_estimate_of_local [Palette] (hlocal : LocalTailEstimate) : TailEstimate := by
  intro q hq L hL j hj x u v m hm f hf hl a b z w d h
  obtain ⟨t,s,ρ,R,D,δ,ht,hs,ht',hs',ha,hb,hρ,hρ',hR,hD,hδ,hc⟩ :=
    h.curve_data hq hL hj hm hl
  obtain ⟨ε,B,hε,hlim,habs⟩ := hlocal q hq L hL j hj x u v m hm f hf hl a b z w d h
    t s ρ R D δ ht hs ht' hs' ha hb hρ hρ' hR hD hδ hc
  have hreg := h.regular_integrals hq hL hj hm hf hc
  have hoff := h.off_limit hq hL hj hm hf hl hc hρ' hR hδ hε
  have hr := (paper_layout_rank_grows q hq L hL j hj).comp hm.tendsto_atTop
  have hS : ∀ᶠ i in atTop, 0 < h.scale i :=
    (hr.eventually (eventually_gt_atTop 0)).mono fun _ hi => leadingScale_pos hi _ _ _
  let E := tcBox t s ε
  have hE : MeasurableSet E := tcBox_measurable _ _ _
  have hoff' : Tendsto (fun i => (∫ y in Eᶜ, h.integrand i y ∂cubeMeasure 7) /
      (h.scale i:ℂ)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hoff
    filter_upwards [hS] with i hi
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hi.le]
    exact div_le_div_of_nonneg_right (norm_integral_le_integral_norm _) hi.le
  have hall : Tendsto (fun i => (∫ y, h.integrand i y ∂cubeMeasure 7) /
      (h.scale i:ℂ)) atTop (𝓝 (d:ℂ)) := by
    have hsum := hlim.add hoff'
    rw [add_zero] at hsum
    apply hsum.congr'
    filter_upwards [hreg] with i hi
    change (∫ y in E, h.integrand i y ∂cubeMeasure 7) / (h.scale i:ℂ) +
      (∫ y in Eᶜ, h.integrand i y ∂cubeMeasure 7) / (h.scale i:ℂ) = _
    rw [← add_div,integral_add_compl hE hi.2.2]
  let p (i : ℕ) := columnMultiplier (f i) q L j (m i) (z i) (w i)
  have hp : Tendsto (fun i => (p i).re) atTop (𝓝 d) := by
    simpa only [p,Function.comp_def,Complex.ofReal_re] using
      (Complex.continuous_re.tendsto _).comp h.limit
  have hsub := (hall.sub hp.ofReal).norm
  rw [sub_self,norm_zero] at hsub
  have hd := abs_pos.mpr h.ne_zero
  let C := max 1 ((B+1)/(|d|/2))
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨ρ,C,hρ.le,hρ',hC,?_⟩
  filter_upwards [hS,hreg,habs,hoff.eventually_lt_const zero_lt_one,
    hp.abs.eventually_const_lt (show |d|/2 < |d| by linarith only [hd]),h.eventual,
    hsub.eventually_lt_const (show 0 < |d|/16 by linarith only [hd])] with i hi hr' ha' ho hpi hev hni
  have hnorm : (∫ y, ‖h.integrand i y‖ ∂cubeMeasure 7) / h.scale i ≤ B+1 := by
    rw [← integral_add_compl hE hr'.2.2.norm,add_div]
    exact add_le_add ha' ho.le
  have hre : d/|d| * |(p i).re| = (p i).re := by
    have := hev.2
    change 0 < d * (p i).re at this
    rcases lt_or_gt_of_ne h.ne_zero with h0 | h0
    · have h1 : (p i).re < 0 := neg_of_mul_pos_right this h0.le
      rw [abs_of_neg h0,abs_of_neg h1,div_neg,div_self h0.ne]; ring
    · have h1 : 0 < (p i).re := pos_of_mul_pos_right this h0.le
      rw [abs_of_pos h0,abs_of_pos h1,div_self h0.ne',one_mul]
  have htest := tc_local_numeric (p := p i) (y := ∫ y, h.integrand i y ∂cubeMeasure 7)
    hi hC (le_max_right _ _) hd hpi.le hre hni.le hnorm
  exact ⟨contourNodes (h.contours i),contourJacobian (h.contours i),hr'.1,hr'.2.1,hr'.2.2,
    htest.1,htest.2⟩

end Hopkins
