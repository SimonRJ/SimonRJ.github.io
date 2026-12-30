import Hopkins.BoundarySlope
import Mathlib.Analysis.Complex.Schwarz

/-!
# An inverse branch cannot escape through the boundary

Only one successful oscillation scale for each constant is needed. The
radial lift gives an estimate for an exponential increment. An intermediate
value argument and a quadratic remainder estimate then control the actual
increment without choosing a branch of the logarithm.
-/
namespace Hopkins
open Set Metric

def NoFlatAt (g : ℂ → ℂ) (δ C : ℝ) : Prop :=
  ∀ (p : ℝ → ℂ) (a b : ℝ), a ≤ b → ContinuousOn p (Icc a b) →
    ‖p a‖ = 1 - 2*δ → ‖p b - p a‖ = δ/8 →
    (∀ t ∈ Icc a b, ‖p t - p a‖ ≤ δ/8) →
    ∃ t ∈ Icc a b, C*δ < ‖g (p t) - g (p a)‖

def NoFlatPath (g : ℂ → ℂ) : Prop :=
  ∀ C : ℝ, 0 < C → ∃ δ ∈ Ioo (0:ℝ) (1/128), NoFlatAt g δ C

private theorem first_radius {p : ℝ → ℂ} {a R : ℝ} (ha : a ≤ 1) (hR : 0 < R)
    (hp : ContinuousOn p (Icc a 1)) (he : R ≤ ‖p 1 - p a‖) :
    ∃ b ∈ Icc a 1, ‖p b - p a‖ = R ∧ ∀ t ∈ Icc a b, ‖p t - p a‖ ≤ R := by
  let D := fun t => ‖p t - p a‖
  have hD : ContinuousOn D (Icc a 1) := (hp.sub continuousOn_const).norm
  have h0 : D a < R := by simpa [D] using hR
  have reach : ∀ t ∈ Icc a 1, R ≤ D t → ∃ u ∈ Icc a t, D u = R := by
    intro t ht hR'
    exact intermediate_value_Icc ht.1 (hD.mono (Icc_subset_Icc le_rfl ht.2))
      (show R ∈ Icc (D a) (D t) from ⟨h0.le,hR'⟩)
  let S := {t | t ∈ Icc a 1 ∧ D t = R}
  have compact : IsCompact S :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_eq hD continuousOn_const)
      (fun _ h => h.1)
  obtain ⟨v,hv,hv'⟩ := reach 1 (right_mem_Icc.mpr ha) he
  obtain ⟨b,hb,hle⟩ := compact.exists_isMinOn ⟨v,hv,hv'⟩ continuousOn_id
  refine ⟨b,hb.1,hb.2,?_⟩
  intro t ht
  by_cases h : t = b
  · exact h.symm ▸ hb.2.le
  by_contra! hn
  obtain ⟨u,hu,hu'⟩ := reach t ⟨ht.1,ht.2.trans hb.1.2⟩ hn.le
  have bu : b ≤ u := hle (show u ∈ S from ⟨⟨hu.1,hu.2.trans (ht.2.trans hb.1.2)⟩,hu'⟩)
  exact h (le_antisymm ht.2 (bu.trans hu.2))

private theorem lift_exp_bound {x y d : ℂ} {δ a t : ℝ}
    (hδ : δ ∈ Ioo (0:ℝ) (1/128)) (hx : ‖x‖ = 1 - 2*δ)
    (ha : ‖x‖ ≤ a) (hat : a ≤ t) (ht : t ≤ 1) (hy : ‖y - x‖ ≤ δ/8)
    (he : Complex.exp d * x * t = y * a) : ‖Complex.exp d - 1‖ ≤ 12 * δ := by
  have hx' : 1/2 ≤ ‖x‖ := by linarith only [hx,hδ.2]
  have ha' : 0 ≤ a := (norm_nonneg _).trans ha
  have ht' : 0 ≤ t := ha'.trans hat
  have hbound : ‖(Complex.exp d - 1) * x * t‖ ≤ 3 * δ := by
    have hid : (Complex.exp d - 1) * x * t = (y-x)*a - x*((t-a:ℝ):ℂ) := by
      rw [sub_mul,one_mul,sub_mul,he,Complex.ofReal_sub]
      ring
    rw [hid]
    apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg ha',
      Real.norm_of_nonneg (sub_nonneg.mpr hat)]
    have k1 := mul_le_of_le_one_right (norm_nonneg (y-x)) (hat.trans ht)
    have k2 := mul_le_of_le_one_left (sub_nonneg.mpr hat) (ha.trans (hat.trans ht))
    linarith only [k1,k2,hy,ht,ha,hx,hδ.1]
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht'] at hbound
  have lower := mul_le_mul
    (mul_le_mul_of_nonneg_left hx' (norm_nonneg (Complex.exp d - 1)))
    (hx'.trans (ha.trans hat)) (by norm_num) (by positivity)
  linarith only [lower,hbound]

private theorem small_log {D : ℝ → ℂ} {a b δ : ℝ} (hδ : δ ∈ Ioo (0:ℝ) (1/128))
    (hD : ContinuousOn D (Icc a b)) (h0 : D a = 0)
    (he : ∀ t ∈ Icc a b, ‖Complex.exp (D t) - 1‖ ≤ 12*δ) :
    ∀ t ∈ Icc a b, ‖D t‖ ≤ 32 * δ := by
  intro t ht
  by_contra! hlarge
  have hzero : ‖D a‖ ≤ 32 * δ := by rw [h0,norm_zero]; linarith only [hδ.1]
  obtain ⟨u,hu,hd⟩ := intermediate_value_Icc ht.1
    (hD.norm.mono (Icc_subset_Icc le_rfl ht.2))
    (show 32*δ ∈ Icc ‖D a‖ ‖D t‖ from ⟨hzero,hlarge.le⟩)
  change ‖D u‖ = 32*δ at hd
  have hsmall : ‖D u‖ ≤ 1/2 := by linarith only [hd,hδ.2]
  have h2 := mul_le_mul_of_nonneg_left hsmall (norm_nonneg (D u))
  have h3 := Complex.norm_exp_sub_one_sub_id_le (show ‖D u‖ ≤ 1 by linarith only [hsmall])
  have h4 := norm_le_norm_add_norm_sub (Complex.exp (D u) - 1) (D u)
  rw [sq] at h3
  linarith only [h2,h3,h4,he u ⟨hu.1,hu.2.trans ht.2⟩,hd,hδ.1]

private theorem lift_eq {x y w u v : ℂ} {a t : ℝ}
    (hx : x * Complex.exp (-u) = (a : ℂ)*w)
    (hy : y * Complex.exp (-v) = (t : ℂ)*w) :
    Complex.exp (v-u) * x * t = y * a := by
  apply mul_right_cancel₀ (Complex.exp_ne_zero (-v))
  calc
    _ = x * (Complex.exp (v-u) * Complex.exp (-v)) * t := by ring
    _ = _ := by
      rw [← Complex.exp_add,show v-u + -v = -u by ring,hx]
      calc
        _ = ((t:ℂ)*w)*a := by ring
        _ = _ := by rw [← hy]; ring

/-- A continuous radial lift satisfying the Schwarz estimate cannot
reach within δ of the boundary on a successful oscillation scale. -/
theorem lifted_segment_bound {p g : ℂ → ℂ} {q : ℕ} {R δ : ℝ} {w : ℂ}
    (hq : 0 < q) (hR : 0 < R) (hg : ContinuousOn g (ball 0 1))
    (hp : ContinuousOn p (ball 0 R))
    (hb : ∀ z ∈ ball (0:ℂ) R, ‖p z‖ ≤ ‖z‖ / R)
    (he : ∀ z ∈ ball (0:ℂ) R, p z * Complex.exp (-(g (p z) / (q:ℂ))) = z)
    (hδ : δ ∈ Ioo (0:ℝ) (1/128)) (hn : NoFlatAt g δ (32 * q))
    (hw : w ∈ ball (0:ℂ) R) : ‖p w‖ ≤ 1 - δ := by
  by_contra! hnear
  let f := fun t : ℝ => p ((t:ℂ)*w)
  have hline : MapsTo (fun t : ℝ => (t:ℂ)*w) (Icc 0 1) (ball 0 R) := by
    intro t ht
    rw [mem_ball_zero_iff,norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg w) ht.2).trans_lt (mem_ball_zero_iff.mp hw)
  have hfc : ContinuousOn f (Icc 0 1) :=
    hp.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn hline
  have hsmall (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖f t‖ ≤ t := by
    apply (hb _ (hline ht)).trans
    rw [div_le_iff₀ hR,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hw).le ht.1
  have hinside : MapsTo f (Icc 0 1) (ball 0 1) := by
    intro t ht
    exact mem_ball_zero_iff.mpr ((hb _ (hline ht)).trans_lt
      ((div_lt_one hR).mpr (mem_ball_zero_iff.mp (hline ht))))
  have hzero : ‖f 0‖ ≤ 0 := hsmall _ (left_mem_Icc.mpr zero_le_one)
  have hf1 : 1 - δ < ‖f 1‖ := by simpa [f] using hnear
  obtain ⟨a,ha,hfa⟩ := intermediate_value_Icc zero_le_one hfc.norm
    (show 1-2*δ ∈ Icc ‖f 0‖ ‖f 1‖ from
      ⟨by linarith only [hzero,hδ.2], by linarith only [hδ.1,hf1]⟩)
  change ‖f a‖ = 1 - 2*δ at hfa
  have hdist : δ/8 ≤ ‖f 1 - f a‖ := by
    have h := norm_le_norm_add_norm_sub (f a) (f 1)
    rw [norm_sub_rev] at h
    linarith only [h,hfa,hf1,hδ.1]
  obtain ⟨b,hb',hfb,hdist'⟩ := first_radius ha.2
    (show 0 < δ / 8 by linarith only [hδ.1]) (hfc.mono (Icc_subset_Icc ha.1 le_rfl)) hdist
  have hsub : Icc a b ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc ha.1 hb'.2
  let D := fun t : ℝ => g (f t) / (q:ℂ) - g (f a) / (q:ℂ)
  have hD : ContinuousOn D (Icc a b) :=
    ((((hg.comp hfc hinside).div_const _).sub continuousOn_const).mono hsub)
  have hD0 : D a = 0 := sub_self _
  have hde (t : ℝ) (ht : t ∈ Icc a b) : ‖Complex.exp (D t) - 1‖ ≤ 12*δ :=
    lift_exp_bound hδ hfa (hsmall a ha) ht.1 (hsub ht).2 (hdist' _ ht)
      (lift_eq (he _ (hline ha)) (he _ (hline (hsub ht))))
  obtain ⟨t,ht,hbig⟩ := hn f a b hb'.1 (hfc.mono hsub) hfa hfb hdist'
  have hlt := small_log hδ hD hD0 hde t ht
  unfold D at hlt
  rw [← sub_div,norm_div, Complex.norm_natCast, div_le_iff₀ (Nat.cast_pos.mpr hq)] at hlt
  linarith only [hbig,hlt]

/-- Uniform containment from the inverse equation, Schwarz comparison,
and the no-flat-path condition. -/
theorem inverse_nonescape {g ψ : ℂ → ℂ} {q : ℕ} {R : ℝ}
    (hq : 0 < q) (hR : 0 < R) (hg : ContinuousOn g (ball 0 1))
    (hp : ContinuousOn ψ (ball 0 R))
    (hb : ∀ w ∈ ball (0:ℂ) R, ‖ψ w‖ ≤ ‖w‖ / R)
    (he : ∀ w ∈ ball (0:ℂ) R, ψ w * Complex.exp (-(g (ψ w) / (q:ℂ))) = w)
    (hn : NoFlatPath g) : ∃ r ∈ Ioo (0:ℝ) 1, ∀ w ∈ ball (0:ℂ) R, ‖ψ w‖ ≤ r := by
  obtain ⟨δ,hδ,hs⟩ := hn (32 * q) (by positivity)
  exact ⟨1-δ,⟨by linarith only [hδ.2],by linarith only [hδ.1]⟩,
    fun _ hw => lifted_segment_bound hq hR hg hp hb he hδ hs hw⟩

/-- A holomorphic inverse into the unit disk automatically satisfies
the Schwarz comparison and thus has range in a compact subdisk. -/
theorem inverse_nonescape_of_holomorphic {g ψ : ℂ → ℂ} {q : ℕ} {R : ℝ}
    (hq : 0 < q) (hR : 0 < R) (hg : ContinuousOn g (ball 0 1))
    (hp : DifferentiableOn ℂ ψ (ball 0 R)) (hm : MapsTo ψ (ball 0 R) (ball 0 1))
    (he : ∀ w ∈ ball (0:ℂ) R, ψ w * Complex.exp (-(g (ψ w) / (q:ℂ))) = w)
    (hn : NoFlatPath g) : ∃ r ∈ Ioo (0:ℝ) 1, ∀ w ∈ ball (0:ℂ) R, ‖ψ w‖ ≤ r := by
  have h0 := (mul_eq_zero.mp (he 0 (mem_ball_self hR))).resolve_right (Complex.exp_ne_zero _)
  apply inverse_nonescape hq hR hg hp.continuousOn _ he hn
  intro w hw
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hp
    (show MapsTo ψ (ball 0 R) (ball (ψ 0) 1) by rwa [h0]) hw
  rwa [h0,dist_zero_right,dist_zero_right,div_mul_eq_mul_div, one_mul] at h

end Hopkins
