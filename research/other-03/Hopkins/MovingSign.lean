import Hopkins.MovingData
import Hopkins.PairPersistence

/-!
# Balanced multiplier on the finite saddle paths

The finite phases, ranks and cluster ratios in this result all come
from the actual columns and the two rounded offsets of the construction.
No choice of an arbitrary leading coefficient is used.
-/
noncomputable section
namespace Hopkins
open Filter Topology
open scoped ComplexConjugate

theorem signed_multiplier_real (A : ℕ → ℝ) (g : ℂ → ℂ) (p q : ℝ)
    (L : ℕ) {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) (hne : z ≠ w) :
    (signedMultiplier A g p q L z w).im = 0 := by
  obtain ⟨a,_,ea⟩ := balanced_interaction_pos A hz hw hne
  obtain ⟨b,_,eb⟩ := opposite_saddles_pos hz
  obtain ⟨c,_,ec⟩ := opposite_saddles_pos hw
  have hz' : z ≠ 0 := by
    rintro rfl
    simp at hz
  have hw' : w ≠ 0 := by
    rintro rfl
    simp at hw
  rw [signedMultiplier, saddleTailFactor, ea,eb,ec,
    (inverse_schur_values hz' L).1,(inverse_schur_values hw' L).2]
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_im]

variable {x : ℕ → ℝ} {m : ℕ → ℕ} {f : ℕ → ℕ → ℕ}

theorem moving_signed_multiplier [Palette] {q j L : ℕ} (hq : 1 ≤ q) (hL : 3 ≤ L) (hj : 2 ≤ j)
    {u v : ℝ} (h : PairAt x q j u v) (hs : chebU u (L-1) * chebCube v (L-3) ≠ 0)
    (hm : StrictMono m) (hf : ProfileLimit (stretch OPAC038.Limit.alpha) x m f) :
    ∃ (a b : ℂ) (z w : ℕ → ℂ) (d : ℝ), MovingSignData x q L j u v m f a b z w d := by
  obtain ⟨a,b,ha,hb,hne,d,hd,he,ht⟩ := pairAt_signed_multiplier hq hL hj h hs
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have hj' : (1:ℝ) < j := Nat.one_lt_cast.mpr hj
  have hγ := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hj')).mpr hj')
  have hp := phase_analytic (r := fun i => (paperRank q L j (m i) : ℝ)) hf hγ
    ((paper_layout_scale q hq L hL j hj).comp hm.tendsto_atTop)
  have hu := paper_phase_limit q hq L hL j hj hm hf
  have hsy : ∀ᶠ i in atTop, ∀ y ∈ Metric.ball (0:ℂ) 1,
      movingPhase q L j m f i (conj y) = conj (movingPhase q L j m f i y) :=
    Eventually.of_forall fun _ _ _ => phaseSeries_conj _ _
  obtain ⟨hr,hr'⟩ := paper_layout_ratios q hq L hL j hj
  obtain ⟨z,hz,hzp⟩ := ha.persist (Q := movingFirst q L j m) (G := movingPhase q L j m f)
    (by positivity) hp.1 hp.2 hu hsy (hr.comp hm.tendsto_atTop)
  obtain ⟨w,hw,hwp⟩ := hb.persist (Q := movingSecond q L j m) (G := movingPhase q L j m f)
    hq' hp.1 hp.2 hu hsy (hr'.comp hm.tendsto_atTop)
  have hlim := ht hm hf hz hw
  refine ⟨a,b,z,w,d,ha,hb,hne,hz,hw,hzp,hwp,hd,he,hlim,?_⟩
  have d0 : d ≠ 0 := by rintro rfl; simp at hd
  have hv := (((Complex.continuous_re.tendsto (d : ℂ)).comp hlim).const_mul d).eventually_const_lt
    (show 0 < d * (d : ℂ).re from mul_self_pos.mpr d0)
  have hne' := (hz.sub hw).norm.eventually_const_lt (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  filter_upwards [hzp,hwp,hv,hne'] with i hi hi' hrn hn
  exact ⟨signed_multiplier_real _ _ _ _ _ hi.data.2.1 hi'.data.2.1
    (sub_ne_zero.mp (norm_pos_iff.mp hn)),hrn⟩

end Hopkins
