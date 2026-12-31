import SignLaws.Generic
import Hopkins.PeakSelection

/-!
# First-order motion of the two saddle angles

The first random coordinate is raised by `s/L`, the size parameter is `1 - 1/j`, and the
two ratios are `q + 1/j` and `q`. If `L/j` tends to `b`, the angles of the two saddle
points, multiplied by `L`, move by `b A + b κ + τ s` and `b A + τ s`. Here `τ` and `κ`
are not zero.
-/
noncomputable section
open Filter Topology Set Hopkins MeasureTheory
open scoped ComplexConjugate
namespace SignLaws
variable [Palette]

section slope
variable {f : ℂ → ℂ} {D z₀ w : ℂ} {z : ℕ → ℂ} {L : ℕ → ℂ}

theorem scaled_image (hf : HasDerivAt f D z₀) (hz : Tendsto z atTop (𝓝 z₀))
    (h : Tendsto (fun i => L i * (z i - z₀)) atTop (𝓝 w)) :
    Tendsto (fun i => L i * (f (z i) - f z₀)) atTop (𝓝 (w * D)) := by
  have c := (continuousAt_dslope_same.mpr hf.differentiableAt).tendsto.comp hz
  rw [dslope_same,hf.deriv] at c
  refine (h.mul c).congr fun i => ?_
  rw [← sub_smul_dslope f z₀ (z i),smul_eq_mul,Function.comp_apply,mul_assoc]

theorem scaled_preimage (hf : HasDerivAt f D z₀) (hD : D ≠ 0) (hz : Tendsto z atTop (𝓝 z₀))
    (h : Tendsto (fun i => L i * (f (z i) - f z₀)) atTop (𝓝 w)) :
    Tendsto (fun i => L i * (z i - z₀)) atTop (𝓝 (w / D)) := by
  have c := (continuousAt_dslope_same.mpr hf.differentiableAt).tendsto.comp hz
  rw [dslope_same,hf.deriv] at c
  refine (h.div c hD).congr' ?_
  filter_upwards [c.eventually_ne hD] with i hi
  simp only [Function.comp_apply] at hi
  simp only [Pi.div_apply,Function.comp_apply]
  rw [← sub_smul_dslope f z₀ (z i),smul_eq_mul,← mul_assoc,mul_div_cancel_right₀ _ hi]
end slope

/-- Raise the mean of the exponential variables at part size one by `c`. -/
def shift (c : ℝ) (ω : ℕ → ℝ) : ℕ → ℝ :=
  Function.update ω (pal*1) (Real.exp (-(pal*c)) * ω (pal*1))

theorem shift_value {ω : ℕ → ℝ} (h : ω (pal*1) ∈ Ioc (0:ℝ) 1) {c : ℝ} (hc : 0 ≤ c) :
    movedX ω 1 (Real.exp (-(pal*c)) * ω (pal*1)) - exponentialX ω 1 = c := by
  have p := pal_real
  have h' : 0 < ω (pal*1) ∧ ω (pal*1) ≤ 1 := h
  have e := Real.exp_pos (-(pal*c))
  have e1 : Real.exp (-(pal*c)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hp : 0 < Real.exp (-(pal*c)) * ω (pal*1) ∧ Real.exp (-(pal*c)) * ω (pal*1) ≤ 1 :=
    ⟨mul_pos e h'.1,mul_le_one₀ e1 h'.1.le h'.2⟩
  have v : expQuantile (Real.exp (-(pal*c)) * ω (pal*1)) - baseX ω (pal*1) = pal*c := by
    simp only [baseX,expQuantile,if_pos hp,if_pos h',
      Real.log_mul e.ne' h'.1.ne',Real.log_exp]
    ring
  rw [moved_eq,v,mul_div_cancel_left₀ _ p.ne']
  ring

/-- The moving phase as a combination of three fixed functions. -/
theorem moving_phase {ω : ℕ → ℝ} (hω : BoundedX ω) (h : ω (pal*1) ∈ Ioc (0:ℝ) 1) {c : ℝ}
    (hc : 0 ≤ c) (γ : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    limitPhase (exponentialX (shift c ω)) γ z =
      ((γ⁻¹ : ℝ):ℂ) * (limitPhase (exponentialX ω) 1 z + c * z) +
        (((γ⁻¹ : ℝ):ℂ) - 1) * harmonicPhase z := by
  obtain ⟨C,hC⟩ := bounded_update_at hω 1 (Real.exp (-(pal*c)) * ω (pal*1))
  have := phase_perturb_identity hC γ hz
  change limitPhase (exponentialX (swapX ω 1 _)) γ z = _
  rw [this,phase_update_at hω Nat.one_pos _ hz,shift_value h hc]
  simp

theorem harmonic_analytic : AnalyticOnNhd ℂ harmonicPhase (Metric.ball 0 1) := by
  apply phaseSeries_analytic (B := 1)
  intro k
  by_cases hk : k = 0
  · simp [hk]
  have hk' : 1 ≤ (k : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hk)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (k : ℝ))]
  simpa only [div_one] using one_div_le_one_div_of_le zero_lt_one hk'

theorem combination_limit {g h : ℂ → ℂ} (hg : ContinuousOn g (Metric.ball 0 1))
    (hh : ContinuousOn h (Metric.ball 0 1)) {F : ℕ → ℂ → ℂ} {a b c : ℕ → ℂ}
    (ha : Tendsto a atTop (𝓝 1)) (hb : Tendsto b atTop (𝓝 0)) (hc : Tendsto c atTop (𝓝 0))
    (hF : ∀ᶠ i in atTop, ∀ z ∈ Metric.ball (0:ℂ) 1, F i z = a i * g z + b i * z + c i * h z) :
    TendstoLocallyUniformlyOn F g atTop (Metric.ball 0 1) := by
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball).mpr
  intro K hK hcomp
  obtain ⟨B,hB⟩ := hcomp.exists_bound_of_continuousOn (hg.mono hK)
  obtain ⟨C,hC⟩ := hcomp.exists_bound_of_continuousOn (hh.mono hK)
  have lim : Tendsto (fun i => ‖a i - 1‖ * |B| + ‖b i‖ + ‖c i‖ * |C|) atTop (𝓝 0) := by
    have := (((ha.sub_const 1).norm.mul_const |B|).add hb.norm).add (hc.norm.mul_const |C|)
    simpa using this
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [lim.eventually_lt_const hε,hF] with i hi hf z hz
  rw [dist_comm,dist_eq_norm,hf z (hK hz)]
  have e : a i * g z + b i * z + c i * h z - g z = (a i - 1) * g z + b i * z + c i * h z := by ring
  have nz : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp (hK hz)).le
  rw [e]
  refine lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ?_ ?_)) ?_)) hi
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left ((hB z hz).trans (le_abs_self B)) (norm_nonneg _)
  · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) nz
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left ((hC z hz).trans (le_abs_self C)) (norm_nonneg _)

private theorem im_inv_ne {w : ℂ} (h : w.im ≠ 0) : (w⁻¹).im ≠ 0 := by
  rw [Complex.inv_im]
  have : w ≠ 0 := by rintro rfl; exact h rfl
  exact div_ne_zero (neg_ne_zero.mpr h) (Complex.normSq_pos.mpr this).ne'

/-- One moving saddle point, for the ratio `q + δ/j`. -/
theorem moving_saddle {ω : ℕ → ℝ} (hω : BoundedX ω) (h1 : ω (pal*1) ∈ Ioc (0:ℝ) 1) {q : ℕ}
    (hq : 0 < q) {u : ℝ} {z₀ : ℂ} (hz : PeakWitness (limitPhase (exponentialX ω) 1) q u z₀)
    (hD : dRatio (limitPhase (exponentialX ω) 1) z₀ ≠ 0) (δ : ℝ)
    {L j : ℕ → ℕ} {b s : ℝ} (hs : 0 ≤ s) (hL : Tendsto L atTop atTop)
    (hj : Tendsto j atTop atTop) (hb : Tendsto (fun i => (L i:ℝ) / j i) atTop (𝓝 b)) :
    ∃ α : ℕ → ℝ, Tendsto (fun i => (L i:ℝ) * (α i - z₀.arg)) atTop
        (𝓝 ((((b:ℂ) * (δ - q - z₀ * deriv harmonicPhase z₀) - s * z₀) /
          dRatio (limitPhase (exponentialX ω) 1) z₀ * z₀⁻¹).im)) ∧
      ∀ᶠ i in atTop, PeakPair (limitPhase (exponentialX (shift (s / L i) ω)) (1 - 1/(j i:ℝ)))
        (q + δ / (j i:ℝ)) (Real.cos (α i)) := by
  let g := limitPhase (exponentialX ω) 1
  have hg : AnalyticOnNhd ℂ g (Metric.ball 0 1) := hω.analytic
  let G (i : ℕ) := limitPhase (exponentialX (shift (s / L i) ω)) (1 - 1/(j i:ℝ))
  let Q (i : ℕ) : ℝ := q + δ / (j i:ℝ)
  have hbd (c : ℝ) : BoundedX (shift c ω) := bounded_update_at hω 1 _
  have hG (i : ℕ) : AnalyticOnNhd ℂ (G i) (Metric.ball 0 1) := by
    obtain ⟨C,hC⟩ := hbd (s / L i)
    exact limitPhase_analytic hC _
  have ij : Tendsto (fun i => 1/(j i:ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp hj
  have iL : Tendsto (fun i => s/(L i:ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := s)).div_atTop (tendsto_natCast_atTop_atTop.comp hL)
  have hγ : Tendsto (fun i => (1 - 1/(j i:ℝ))⁻¹) atTop (𝓝 1) := by
    simpa using (ij.const_sub 1).inv₀ (by norm_num)
  have hγ' : Tendsto (fun i => (((1 - 1/(j i:ℝ))⁻¹ : ℝ):ℂ)) atTop (𝓝 1) :=
    (Complex.continuous_ofReal.tendsto 1).comp hγ
  have iL' : Tendsto (fun i => ((s/(L i:ℝ) : ℝ):ℂ)) atTop (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto 0).comp iL
  have form (i : ℕ) (z : ℂ) (hz : z ∈ Metric.ball (0:ℂ) 1) := moving_phase hω h1
    (div_nonneg hs (Nat.cast_nonneg (L i))) (1 - 1/(j i:ℝ)) (mem_ball_zero_iff.mp hz)
  have hl : TendstoLocallyUniformlyOn G g atTop (Metric.ball 0 1) := by
    apply combination_limit hg.continuousOn harmonic_analytic.continuousOn hγ'
      (b := fun i => (((1 - 1/(j i:ℝ))⁻¹ : ℝ):ℂ) * ((s/(L i:ℝ) : ℝ):ℂ))
      (c := fun i => (((1 - 1/(j i:ℝ))⁻¹ : ℝ):ℂ) - 1)
    · simpa using hγ'.mul iL'
    · simpa using hγ'.sub_const 1
    · refine Eventually.of_forall fun i z hz => ?_
      change limitPhase _ _ z = _
      rw [form i z hz]
      simp only [g]; ring
  have hQ : Tendsto Q atTop (𝓝 q) := by
    simpa [Q,div_eq_mul_inv] using (ij.const_mul δ).const_add (q:ℝ)
  obtain ⟨w,hw,he⟩ := hz.persist (Nat.cast_pos.mpr hq) hg (Eventually.of_forall hG) hl
    (Eventually.of_forall fun i z _ => limitPhase_real _ _ z) hQ
  obtain ⟨n0,im0,_,crit⟩ := hz.data
  have z0 : z₀ ≠ 0 := by rintro rfl; simp at im0
  have b0 : z₀ ∈ Metric.ball (0:ℂ) 1 := mem_ball_zero_iff.mpr n0
  have eq0 : ∀ᶠ i in atTop, (L i:ℂ) * (w i * deriv g (w i) - z₀ * deriv g z₀) =
      (((L i:ℝ) / j i : ℝ):ℂ) * (δ - q - w i * deriv harmonicPhase (w i)) -
        ((1/(j i:ℝ) : ℝ):ℂ) * (((L i:ℝ) / j i : ℝ):ℂ) * δ - s * w i := by
    filter_upwards [he,hj.eventually_ge_atTop 2,hL.eventually_ge_atTop 1] with i hi h2 hL1
    obtain ⟨nw,_,_,cw⟩ := hi.data
    have bw : w i ∈ Metric.ball (0:ℂ) 1 := mem_ball_zero_iff.mpr nw
    have ev : G i =ᶠ[𝓝 (w i)] fun z => (((1 - 1/(j i:ℝ))⁻¹ : ℝ):ℂ) *
        (g z + ((s / L i : ℝ):ℂ) * z) + ((((1 - 1/(j i:ℝ))⁻¹ : ℝ):ℂ) - 1) * harmonicPhase z :=
      eventually_of_mem (Metric.isOpen_ball.mem_nhds bw) (form i)
    have d := (((hg _ bw).differentiableAt.hasDerivAt.add
      ((hasDerivAt_id' (w i)).const_mul (((s / L i : ℝ)):ℂ))).const_mul
        (((1 - 1/(j i:ℝ))⁻¹ : ℝ):ℂ)).add
      ((harmonic_analytic _ bw).differentiableAt.hasDerivAt.const_mul
        ((((1 - 1/(j i:ℝ))⁻¹ : ℝ):ℂ) - 1))
    rw [ev.deriv_eq,d.deriv] at cw
    rw [crit]
    have h2' : (2:ℝ) ≤ j i := by exact_mod_cast h2
    have j0 : (j i:ℂ) ≠ 0 := by exact_mod_cast (by omega : j i ≠ 0)
    have L0 : (L i:ℂ) ≠ 0 := by exact_mod_cast (by omega : L i ≠ 0)
    have j1 : (j i:ℂ) - 1 ≠ 0 := by
      have : (j i:ℝ) - 1 ≠ 0 := by linarith
      exact_mod_cast this
    have e1 : (((1 - 1/(j i:ℝ))⁻¹ : ℝ):ℂ) = j i / (j i - 1) := by
      push_cast; field_simp
    simp only [Q] at cw
    rw [e1] at cw
    push_cast at cw ⊢
    have clean : (j i:ℂ)^2 * (deriv g (w i) * L i + s) * w i +
        (j i:ℂ) * (deriv harmonicPhase (w i) * w i * L i) =
        (q * j i + δ) * (j i - 1) * L i := by
      apply mul_left_cancel₀ j1
      field_simp at cw
      linear_combination cw
    have j2 : (j i:ℂ)^2 ≠ 0 := pow_ne_zero 2 j0
    apply mul_left_cancel₀ j2
    have r : (j i:ℂ)^2 * ((L i:ℂ) / j i * (δ - q - w i * deriv harmonicPhase (w i)) -
        1 / (j i:ℂ) * ((L i:ℂ) / j i) * δ - s * w i) =
        (j i:ℂ) * L i * (δ - q - w i * deriv harmonicPhase (w i)) - L i * δ -
          (j i:ℂ)^2 * (s * w i) := by
      field_simp; ring
    rw [r]
    linear_combination clean
  have lim0 : Tendsto (fun i => (L i:ℂ) * (w i * deriv g (w i) - z₀ * deriv g z₀)) atTop
      (𝓝 ((b:ℂ) * (δ - q - z₀ * deriv harmonicPhase z₀) - s * z₀)) := by
    have hh : Tendsto (fun i => deriv harmonicPhase (w i)) atTop (𝓝 (deriv harmonicPhase z₀)) :=
      (harmonic_analytic.deriv _ b0).continuousAt.tendsto.comp hw
    have hb' : Tendsto (fun i => (((L i:ℝ) / j i : ℝ):ℂ)) atTop (𝓝 (b:ℂ)) :=
      (Complex.continuous_ofReal.tendsto b).comp hb
    have ij' : Tendsto (fun i => ((1/(j i:ℝ) : ℝ):ℂ)) atTop (𝓝 0) :=
      (Complex.continuous_ofReal.tendsto 0).comp ij
    have := ((hb'.mul ((hw.mul hh).const_sub ((δ:ℂ) - q))).sub
      ((ij'.mul hb').mul_const (δ:ℂ))).sub (hw.const_mul (s:ℂ))
    simp only [zero_mul,sub_zero] at this
    exact this.congr' (eq0.mono fun i hi => hi.symm)
  have lim1 := scaled_preimage (hasDerivAt_ratio (hg _ b0)) hD hw lim0
  have slit : z₀ ∈ Complex.slitPlane := Or.inr im0.ne'
  have lim2 := scaled_image (Complex.hasDerivAt_log slit) hw lim1
  refine ⟨fun i => (w i).arg,?_,?_⟩
  · have := (Complex.continuous_im.tendsto _).comp lim2
    refine this.congr fun i => ?_
    simp only [Function.comp_apply]
    rw [show (L i:ℂ) = ((L i:ℝ):ℂ) by simp,Complex.im_ofReal_mul,Complex.sub_im,Complex.log_im,
      Complex.log_im]
  · filter_upwards [he] with i hi
    have nw : w i ≠ 0 := by
      intro h0
      have := hi.data.2.1
      rw [h0] at this
      simp at this
    rw [Complex.cos_arg nw]
    obtain ⟨c,hc,hd,hs,t,ht,he',hpos,hu,hp,hp',hh,hg⟩ := hi
    rw [← he'] at hpos hu hh hg
    exact ⟨(hG i).differentiableOn,fun z _ => limitPhase_real _ _ z,c,hc,hd,hs,t,ht,
      hpos,he' ▸ hu,hp,hp',hh,hg⟩

/-- Both saddle points at once. -/
theorem moving_pair {ω : ℕ → ℝ} (hω : BoundedX ω) (h1 : ω (pal*1) ∈ Ioc (0:ℝ) 1) {q : ℕ}
    (hq : 0 < q) {u : ℝ} {z₀ : ℂ} (hz : PeakWitness (limitPhase (exponentialX ω) 1) q u z₀)
    (hD : dRatio (limitPhase (exponentialX ω) 1) z₀ ≠ 0)
    (hD1 : (dRatio (limitPhase (exponentialX ω) 1) z₀).im ≠ 0)
    (hD2 : (z₀ * dRatio (limitPhase (exponentialX ω) 1) z₀).im ≠ 0) :
    ∃ θ A κ τ : ℝ, 0 < θ ∧ θ < Real.pi ∧ κ ≠ 0 ∧ τ ≠ 0 ∧
      ∀ (L j : ℕ → ℕ) (b s : ℝ), 0 ≤ s → Tendsto L atTop atTop → Tendsto j atTop atTop →
        Tendsto (fun i => (L i:ℝ) / j i) atTop (𝓝 b) →
        ∃ α β : ℕ → ℝ, Tendsto (fun i => (L i:ℝ) * (α i - θ)) atTop (𝓝 (b*A + b*κ + τ*s)) ∧
          Tendsto (fun i => (L i:ℝ) * (β i - θ)) atTop (𝓝 (b*A + τ*s)) ∧
          ∀ᶠ i in atTop, PairAt (exponentialX (shift (s / L i) ω)) q (j i)
            (Real.cos (α i)) (Real.cos (β i)) := by
  obtain ⟨_,im0,_,_⟩ := hz.data
  have z0 : z₀ ≠ 0 := by rintro rfl; simp at im0
  let D := dRatio (limitPhase (exponentialX ω) 1) z₀
  let h := z₀ * deriv harmonicPhase z₀
  refine ⟨z₀.arg,((-(q:ℂ) - h) * (z₀ * D)⁻¹).im,((z₀ * D)⁻¹).im,-(D⁻¹).im,?_,?_,
    im_inv_ne hD2,neg_ne_zero.mpr (im_inv_ne hD1),?_⟩
  · have := Complex.arg_nonneg_iff.mpr im0.le
    refine lt_of_le_of_ne this fun h0 => ?_
    exact im0.ne' (Complex.arg_eq_zero_iff.mp h0.symm).2.symm.symm
  · exact lt_of_le_of_ne (Complex.arg_le_pi _) fun h0 => im0.ne' (Complex.arg_eq_pi_iff.mp h0).2
  intro L j b s hs hL hj hb
  obtain ⟨α,ha,pa⟩ := moving_saddle hω h1 hq hz hD 1 hs hL hj hb
  obtain ⟨β,hb',pb⟩ := moving_saddle hω h1 hq hz hD 0 hs hL hj hb
  have calc1 (δ : ℝ) : (((b:ℂ) * (δ - q - z₀ * deriv harmonicPhase z₀) - s * z₀) / D * z₀⁻¹).im =
      b * ((-(q:ℂ) - h) * (z₀ * D)⁻¹).im + δ * b * ((z₀ * D)⁻¹).im + (-(D⁻¹).im) * s := by
    have e : ((b:ℂ) * (δ - q - z₀ * deriv harmonicPhase z₀) - s * z₀) / D * z₀⁻¹ =
        (b:ℂ) * ((-(q:ℂ) - h) * (z₀ * D)⁻¹) + ((δ * b : ℝ):ℂ) * (z₀ * D)⁻¹ - (s:ℂ) * D⁻¹ := by
      have : D ≠ 0 := hD
      simp only [h]
      push_cast
      field_simp
      ring
    rw [e,Complex.sub_im,Complex.add_im,Complex.im_ofReal_mul,Complex.im_ofReal_mul,
      Complex.im_ofReal_mul]
    ring
  refine ⟨α,β,?_,?_,?_⟩
  · have := ha
    rw [calc1] at this
    simpa using this
  · have := hb'
    rw [calc1] at this
    simpa using this
  · filter_upwards [pa,pb] with i h1 h2
    refine ⟨h1,?_⟩
    simpa using h2

end SignLaws
