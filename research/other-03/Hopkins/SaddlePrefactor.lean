import Hopkins.Coupling

/-!
# Sign carried by the two balanced saddle clusters

The Schur factors for the one-row offsets are the homogeneous coefficients
at the inverse saddle nodes. We retain their radial powers rather than
assuming the nodes lie on the unit circle. The opposite-saddle factors
and the cross and analytic interactions are retained as well.

This module is about the proposed balanced prefactor. Its identification
as the leading term of the character integral is a separate question.
-/
noncomputable section
namespace Hopkins
open Filter Topology Finset
open scoped ComplexConjugate

theorem cauchy_homogeneous {R : Type*} [CommRing R] {f g F G : ℕ → R} {t : R}
    (hf : ∀ k, F k = t ^ k * f k) (hg : ∀ k, G k = t ^ k * g k) (n : ℕ) :
    cauchyCoeff F G n = t ^ n * cauchyCoeff f g n := by
  rw [cauchyCoeff, cauchyCoeff, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [hf, hg, ← Finset.mem_antidiagonal.mp hp, pow_add]
  ring

theorem two_homogeneous {R : Type*} [CommRing R] (t a b : R) (n : ℕ) :
    twoCoeff (t*a) (t*b) n = t ^ n * twoCoeff a b n :=
  cauchy_homogeneous (fun k => mul_pow t a k) (fun k => mul_pow t b k) n

theorem six_homogeneous {R : Type*} [CommRing R] (t a b : R) (n : ℕ) :
    sixCoeff (t*a) (t*b) n = t ^ n * sixCoeff a b n :=
  cauchy_homogeneous (two_homogeneous t a b)
    (cauchy_homogeneous (two_homogeneous t a b) (two_homogeneous t a b)) n

theorem inverse_schur_values {z : ℂ} (hz : z ≠ 0) (L : ℕ) :
    twoCoeff z⁻¹ (conj z)⁻¹ (L-1) =
      ((‖z‖⁻¹ ^ (L-1) * chebU (z.re / ‖z‖) (L-1) : ℝ) : ℂ) ∧
    sixCoeff z⁻¹ (conj z)⁻¹ (L-3) =
      ((‖z‖⁻¹ ^ (L-3) * chebCube (z.re / ‖z‖) (L-3) : ℝ) : ℂ) := by
  let u := conj z / (‖z‖ : ℂ)
  have hu : Complex.normSq u = 1 := by
    rw [Complex.normSq_eq_norm_sq, show ‖u‖ = 1 by
      rw [show u = _ from rfl, norm_div, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hz)], one_pow]
  have hre : u.re = z.re / ‖z‖ := by
    unfold u
    rw [Complex.div_ofReal_re, Complex.conj_re]
  have he : z⁻¹ = ((‖z‖⁻¹ : ℝ) : ℂ) * u := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, Complex.ofReal_inv,
      Complex.ofReal_inv, Complex.ofReal_pow]
    unfold u
    rw [div_eq_mul_inv, ← inv_pow]
    ring
  have he' : (conj z)⁻¹ = ((‖z‖⁻¹ : ℝ) : ℂ) * conj u := by
    simpa only [map_inv₀, map_mul, Complex.conj_ofReal] using congrArg (starRingEnd ℂ) he
  obtain ⟨h2,h6⟩ := phase_values u hu L
  rw [he,he',two_homogeneous,six_homogeneous,h2,h6,hre]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, and_self]

/-- Contribution of one pair of occurrences on opposite saddles. -/
def oppositeSaddles (z : ℂ) := (1 - conj z / z) * (1 - z / conj z)

theorem opposite_saddles_pos {z : ℂ} (hz : 0 < z.im) :
    ∃ c : ℝ, 0 < c ∧ oppositeSaddles z = (c : ℂ) := by
  have hn : z ≠ 0 := by
    rintro rfl
    simp at hz
  have h : 1 - conj z / z ≠ 0 := by
    intro he
    exact hz.ne' (Complex.conj_eq_iff_im.mp
      ((div_eq_one_iff_eq hn).mp (sub_eq_zero.mp he).symm))
  refine ⟨_,Complex.normSq_pos.mpr h,?_⟩
  rw [← Complex.mul_conj, map_sub, map_one, map_div₀, starRingEnd_self_apply]
  rfl

def saddleTailFactor (A : ℕ → ℝ) (L : ℕ) (z w : ℂ) :=
  balancedInteraction A z w * oppositeSaddles z * oppositeSaddles w ^ 9 *
    (twoCoeff z⁻¹ (conj z)⁻¹ (L-1) * sixCoeff w⁻¹ (conj w)⁻¹ (L-3))

theorem saddle_tail_sign (A : ℕ → ℝ) {L : ℕ} {z w : ℂ}
    (hz : 0 < z.im) (hw : 0 < w.im) (hne : z ≠ w)
    (hs : chebU (z.re / ‖z‖) (L-1) * chebCube (w.re / ‖w‖) (L-3) ≠ 0) :
    ∃ c : ℝ, 0 < c * (chebU (z.re / ‖z‖) (L-1) * chebCube (w.re / ‖w‖) (L-3)) ∧ saddleTailFactor A L z w = (c : ℂ) := by
  have hz' : z ≠ 0 := by
    rintro rfl
    simp at hz
  have hw' : w ≠ 0 := by
    rintro rfl
    simp at hw
  obtain ⟨a,ha,ea⟩ := balanced_interaction_pos A hz hw hne
  obtain ⟨b,hb,eb⟩ := opposite_saddles_pos hz
  obtain ⟨c,hc,ec⟩ := opposite_saddles_pos hw
  have hp := norm_pos_iff.mpr hz'
  have hq := norm_pos_iff.mpr hw'
  refine ⟨a * b * c^9 * (‖z‖⁻¹ ^ (L-1) * ‖w‖⁻¹ ^ (L-3)) *
    (chebU (z.re / ‖z‖) (L-1) * chebCube (w.re / ‖w‖) (L-3)),
    ?_,?_⟩
  · rw [mul_assoc]
    exact mul_pos (by positivity) (mul_self_pos.mpr hs)
  rw [saddleTailFactor, ea, eb, ec, (inverse_schur_values hz' L).1, (inverse_schur_values hw' L).2]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow]
  ring

private theorem cauchy_moving {F G : ℕ → ℕ → ℂ} {a b : ℕ → ℂ}
    (hf : ∀ k, Tendsto (fun i => F i k) atTop (𝓝 (a k)))
    (hg : ∀ k, Tendsto (fun i => G i k) atTop (𝓝 (b k))) (k : ℕ) :
    Tendsto (fun i => cauchyCoeff (F i) (G i) k) atTop (𝓝 (cauchyCoeff a b k)) :=
  tendsto_finset_sum _ (fun p _ => (hf p.1).mul (hg p.2))

theorem inverse_schur_limit {z : ℕ → ℂ} {a : ℂ} (hz : Tendsto z atTop (𝓝 a))
    (ha : a ≠ 0) (L : ℕ) :
    Tendsto (fun i => twoCoeff (z i)⁻¹ (conj (z i))⁻¹ (L-1)) atTop
      (𝓝 (twoCoeff a⁻¹ (conj a)⁻¹ (L-1))) ∧
    Tendsto (fun i => sixCoeff (z i)⁻¹ (conj (z i))⁻¹ (L-3)) atTop
      (𝓝 (sixCoeff a⁻¹ (conj a)⁻¹ (L-3))) := by
  have hc := (Complex.continuous_conj.tendsto a).comp hz
  have ha' : conj a ≠ 0 := by simpa using ha
  have hr (k : ℕ) : Tendsto (fun i => twoCoeff (z i)⁻¹ (conj (z i))⁻¹ k)
      atTop (𝓝 (twoCoeff a⁻¹ (conj a)⁻¹ k)) :=
    cauchy_moving (fun h => (hz.inv₀ ha).pow h) (fun h => (hc.inv₀ ha').pow h) k
  exact ⟨hr _, cauchy_moving hr (cauchy_moving hr hr) _⟩

theorem opposite_saddles_limit {z : ℕ → ℂ} {a : ℂ} (hz : Tendsto z atTop (𝓝 a))
    (ha : a ≠ 0) : Tendsto (fun i => oppositeSaddles (z i)) atTop (𝓝 (oppositeSaddles a)) := by
  have hc := (Complex.continuous_conj.tendsto a).comp hz
  have ha' : conj a ≠ 0 := by simpa using ha
  exact ((hc.div hz ha).const_sub 1).mul ((hz.div hc ha').const_sub 1)

variable {x : ℕ → ℝ} {m : ℕ → ℕ} {f : ℕ → ℕ → ℕ}

theorem saddle_tail_limit [Palette] (q : ℕ) (hq : 1 ≤ q) (L : ℕ) (hL : 3 ≤ L)
    (j : ℕ) (hj : 2 ≤ j) (hm : StrictMono m)
    (hf : ProfileLimit (stretch OPAC038.Limit.alpha) x m f)
    {z w : ℕ → ℂ} {a b : ℂ} (hz : Tendsto z atTop (𝓝 a)) (hw : Tendsto w atTop (𝓝 b))
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hai : 0 < a.im) (hbi : 0 < b.im) :
    Tendsto (fun i => saddleTailFactor (columnCouplingCoeff (f i)
      (paperRank q L j (m i) : ℝ)) L (z i) (w i)) atTop
      (𝓝 (saddleTailFactor (limitCouplingCoeff x (1 - 1/(j:ℝ))) L a b)) := by
  have ha' : a ≠ 0 := by
    rintro rfl
    simp at hai
  have hb' : b ≠ 0 := by
    rintro rfl
    simp at hbi
  have hh := paper_interaction_limit q hq L hL j hj hm hf hz hw ha hb hai
  exact ((hh.mul (opposite_saddles_limit hz ha')).mul ((opposite_saddles_limit hw hb').pow 9)).mul
    (((inverse_schur_limit hz ha' L).1).mul ((inverse_schur_limit hw hb' L).2))

/-- The upper node and the entire contour witnessing a given peak pair. -/
def PeakWitness (g : ℂ → ℂ) (q u : ℝ) (z : ℂ) : Prop :=
  ∃ c : ℝ → ℂ, OneTurn c ∧ ContDiffOn ℝ 1 c (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, c (1-t) = conj (c t)) ∧
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, c t = z ∧ 0 < z.im ∧ u = z.re / ‖z‖ ∧
      PeakAt c g q t ∧ PeakAt c g q (1-t) ∧
      cost g q (c (1-t)) = cost g q z ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, s ≠ t → s ≠ 1-t → cost g q (c s) < cost g q z

theorem PeakPair.witness {g : ℂ → ℂ} {q u : ℝ} (h : PeakPair g q u) :
    ∃ z : ℂ, PeakWitness g q u z := by
  obtain ⟨_,_,c,hc,hreg,hconj,t,ht,hr⟩ := h
  exact ⟨c t,c,hc,hreg,hconj,t,ht,rfl,hr⟩

theorem PeakWitness.data {g : ℂ → ℂ} {q u : ℝ} {z : ℂ} (h : PeakWitness g q u z) :
    ‖z‖ < 1 ∧ 0 < z.im ∧ u = z.re / ‖z‖ ∧ z * deriv g z = (q : ℂ) := by
  obtain ⟨c,hc,_,_,t,ht,rfl,hi,hu,hp,_⟩ := h
  exact ⟨(hc.disk t ⟨ht.1.le,ht.2.le⟩).2,hi,hu,hp.2.2.1⟩

theorem pairAt_tail_sign {q j L : ℕ} (hj : 2 ≤ j) {u v : ℝ} (h : PairAt x q j u v)
    (hs : chebU u (L-1) * chebCube v (L-3) ≠ 0) :
    ∃ a b : ℂ, PeakWitness (limitPhase x (1 - 1/(j:ℝ))) (q + 1/(j:ℝ)) u a ∧
      PeakWitness (limitPhase x (1 - 1/(j:ℝ))) q v b ∧ a ≠ b ∧
      ∃ c : ℝ, 0 < c * (chebU u (L-1) * chebCube v (L-3)) ∧ saddleTailFactor (limitCouplingCoeff x (1 - 1/(j:ℝ))) L a b = (c : ℂ) := by
  obtain ⟨a,ha⟩ := h.1.witness
  obtain ⟨b,hb⟩ := h.2.witness
  obtain ⟨_,ha',hu,hea⟩ := ha.data
  obtain ⟨_,hb',hv,heb⟩ := hb.data
  rw [Complex.ofReal_natCast] at heb
  have hne := cluster_saddles_distinct hj hea heb
  subst hu hv
  exact ⟨a,b,ha,hb,hne,saddle_tail_sign _ ha' hb' hne hs⟩

end Hopkins
