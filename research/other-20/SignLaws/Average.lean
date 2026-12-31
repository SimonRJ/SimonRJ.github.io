import SignLaws.Move

/-!
# Averages over small shifts of one coordinate

Raising the first exponential variable by `c` changes probabilities by a factor of at
most `exp (pal*c)`. So lower bounds for averages over shifts `s/L`, `0 < s ≤ S`, give lower
bounds for the probabilities themselves when `L` tends to infinity.
-/
noncomputable section
open Filter Topology Set Hopkins MeasureTheory
open scoped ENNReal
namespace SignLaws
variable [Palette]

theorem measurable_shift : Measurable (fun p : ℝ × (ℕ → ℝ) => shift p.1 p.2) := by
  apply measurable_pi_lambda
  intro i
  by_cases hi : i = pal*1
  · subst i
    simp only [shift,Function.update_self]
    generalize hk : pal*1 = k
    have a : Measurable (fun p : ℝ × (ℕ → ℝ) => Real.exp (-(pal*p.1))) :=
      Real.measurable_exp.comp (measurable_fst.const_mul _).neg
    have b : Measurable (fun p : ℝ × (ℕ → ℝ) => p.2 k) :=
      Measurable.comp (measurable_pi_apply k) measurable_snd
    exact a.mul b
  · simp only [shift,Function.update_of_ne hi]
    exact (measurable_pi_apply i).comp measurable_snd

theorem measurable_shift_at (c : ℝ) : Measurable (shift c) :=
  Measurable.comp (g := fun p : ℝ × (ℕ → ℝ) => shift p.1 p.2) (f := fun ω => (c,ω))
    measurable_shift measurable_prodMk_left

theorem shift_measure {N : Set (ℕ → ℝ)} (hN : MeasurableSet N) (c : ℝ) (hc : 0 ≤ c) :
    model (shift c ⁻¹' N) ≤ ENNReal.ofReal (Real.exp (pal*c)) * model N := by
  have hs : Measurable (shift c) := measurable_shift_at c
  have hr := measurable_resample (pal*1)
  have e1 : model (shift c ⁻¹' N) =
      ∫⁻ ω, uniform01 {u | Function.update ω (pal*1) (Real.exp (-(pal*c)) * u) ∈ N} ∂model := by
    conv_lhs => rw [← resample_map (pal*1)]
    rw [Measure.map_apply hr (hs hN),Measure.prod_apply (hr (hs hN))]
    refine lintegral_congr fun ω => ?_
    congr 1
    ext u
    simp only [mem_preimage,mem_setOf_eq,resample,shift,Function.update_self,Function.update_idem]
  have e2 : model N = ∫⁻ ω, uniform01 {u | Function.update ω (pal*1) u ∈ N} ∂model := by
    conv_lhs => rw [← resample_map (pal*1)]
    rw [Measure.map_apply hr hN,Measure.prod_apply (hr hN)]
    rfl
  have m2 (ω : ℕ → ℝ) : MeasurableSet {u : ℝ | Function.update ω (pal*1) u ∈ N} :=
    (hr.comp (measurable_const.prodMk measurable_id)) hN
  rw [e1,e2,← lintegral_const_mul]
  · refine lintegral_mono fun ω => ?_
    let B := {u : ℝ | Function.update ω (pal*1) u ∈ N}
    have mm : Measurable (fun u : ℝ => Real.exp (-(pal*c)) * u) := measurable_const_mul _
    change volume.restrict (Ioc (0:ℝ) 1) ((fun u => Real.exp (-(pal*c)) * u) ⁻¹' B) ≤
      _ * volume.restrict (Ioc (0:ℝ) 1) B
    rw [Measure.restrict_apply (mm (m2 ω)),Measure.restrict_apply (m2 ω)]
    have sub : (fun u => Real.exp (-(pal*c)) * u) ⁻¹' B ∩ Ioc 0 1 ⊆
        (fun u => Real.exp (-(pal*c)) * u) ⁻¹' (B ∩ Ioc 0 1) := by
      rintro u ⟨hu,h0,h1⟩
      exact ⟨hu,mul_pos (Real.exp_pos _) h0,
        mul_le_one₀ (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg pal_real.le hc))) h0.le h1⟩
    refine (measure_mono sub).trans_eq ?_
    rw [Real.volume_preimage_mul_left (Real.exp_ne_zero _),← Real.exp_neg,neg_neg,
      abs_of_pos (Real.exp_pos (pal*c))]
  · have hh : MeasurableSet (resample (pal*1) ⁻¹' N) := hr hN
    have := measurable_measure_prodMk_left (ν := uniform01) hh
    exact this

theorem le_liminf_of_subseq {c : ℕ → ℝ≥0∞} {a : ℝ≥0∞}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      a ≤ liminf (c ∘ φ ∘ ψ) atTop) : a ≤ liminf c atTop := by
  by_contra! hn
  obtain ⟨a',h1,h2⟩ := exists_between hn
  have fr := frequently_lt_of_liminf_lt (by isBoundedDefault) h1
  obtain ⟨φ,hφ,hc⟩ := extraction_of_frequently_atTop fr
  obtain ⟨ψ,_,hl⟩ := h φ hφ
  have : liminf (c ∘ φ ∘ ψ) atTop ≤ a' :=
    liminf_le_of_le (by isBoundedDefault) (fun b hb => by
      obtain ⟨n,hn⟩ := hb.exists
      exact hn.trans (hc (ψ n)).le)
  exact absurd (hl.trans this) (not_le.mpr h2)

variable {Y : Type*} [MeasurableSpace Y]

/-- The average of an indicator over the parameter and over the shifts. -/
def swept (ν : Measure Y) (L : ℕ) (S : ℝ) (N : Set (Y × (ℕ → ℝ))) (ω : ℕ → ℝ) : ℝ≥0∞ :=
  ∫⁻ y, (∫⁻ s in Ioc (0:ℝ) S, N.indicator (1 : Y × (ℕ → ℝ) → ℝ≥0∞) (y, shift (s / L) ω)) ∂ν

theorem swept_measurable_aux {N : Set (Y × (ℕ → ℝ))} (hN : MeasurableSet N) (L : ℕ) :
    Measurable (fun p : ((ℕ → ℝ) × Y) × ℝ =>
      N.indicator (1 : Y × (ℕ → ℝ) → ℝ≥0∞) (p.1.2, shift (p.2 / L) p.1.1)) := by
  have a : Measurable (fun p : ((ℕ → ℝ) × Y) × ℝ => p.1.2) := measurable_snd.comp measurable_fst
  have b : Measurable (fun p : ((ℕ → ℝ) × Y) × ℝ => p.1.1) := measurable_fst.comp measurable_fst
  have c : Measurable (fun p : ((ℕ → ℝ) × Y) × ℝ => p.2 / (L:ℝ)) := measurable_snd.div_const _
  have d : Measurable (fun p : ((ℕ → ℝ) × Y) × ℝ => shift (p.2 / L) p.1.1) :=
    Measurable.comp (g := fun p : ℝ × (ℕ → ℝ) => shift p.1 p.2)
      (f := fun p : ((ℕ → ℝ) × Y) × ℝ => (p.2 / (L:ℝ), p.1.1)) measurable_shift (c.prodMk b)
  have e : Measurable (N.indicator (1 : Y × (ℕ → ℝ) → ℝ≥0∞)) := measurable_one.indicator hN
  exact Measurable.comp (g := N.indicator (1 : Y × (ℕ → ℝ) → ℝ≥0∞))
    (f := fun p : ((ℕ → ℝ) × Y) × ℝ => (p.1.2, shift (p.2 / L) p.1.1)) e (a.prodMk d)

theorem swept_measurable (ν : Measure Y) [SFinite ν] {N : Set (Y × (ℕ → ℝ))}
    (hN : MeasurableSet N) (L : ℕ) (S : ℝ) : Measurable (swept ν L S N) := by
  have m1 := (swept_measurable_aux hN L).lintegral_prod_right' (ν := volume.restrict (Ioc 0 S))
  exact m1.lintegral_prod_right' (ν := ν)

theorem swept_integral (ν : Measure Y) [SFinite ν] {N : Set (Y × (ℕ → ℝ))}
    (hN : MeasurableSet N) (L : ℕ) {S : ℝ} (hS : 0 ≤ S) :
    ∫⁻ ω, swept ν L S N ω ∂model ≤
      ENNReal.ofReal (S * Real.exp (pal*(S / L))) * ∫⁻ y, model {ω | (y,ω) ∈ N} ∂ν := by
  have m0 := swept_measurable_aux hN L
  have m1 := m0.lintegral_prod_right' (ν := volume.restrict (Ioc 0 S))
  have hNy (y : Y) : MeasurableSet {ω | (y,ω) ∈ N} := (measurable_const.prodMk measurable_id) hN
  unfold swept
  rw [lintegral_lintegral_swap m1.aemeasurable,
    ← lintegral_const_mul (f := fun y => model {ω | (y,ω) ∈ N}) _
      (measurable_measure_prodMk_left hN)]
  refine lintegral_mono fun y => ?_
  have m2 : Measurable (fun p : (ℕ → ℝ) × ℝ =>
      N.indicator (1 : Y × (ℕ → ℝ) → ℝ≥0∞) (y, shift (p.2 / L) p.1)) :=
    m0.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  rw [lintegral_lintegral_swap (μ := model) (ν := volume.restrict (Ioc (0:ℝ) S))
    (f := fun ω s => N.indicator (1 : Y × (ℕ → ℝ) → ℝ≥0∞) (y, shift (s / L) ω)) m2.aemeasurable]
  have bound (s : ℝ) (hs : s ∈ Ioc 0 S) :
      ∫⁻ ω, N.indicator (1 : Y × (ℕ → ℝ) → ℝ≥0∞) (y, shift (s / L) ω) ∂model ≤
        ENNReal.ofReal (Real.exp (pal*(S / L))) * model {ω | (y,ω) ∈ N} := by
    have hm : MeasurableSet (shift (s / L) ⁻¹' {ω | (y,ω) ∈ N}) :=
      measurable_shift_at _ (hNy y)
    have : (fun ω => N.indicator (1 : Y × (ℕ → ℝ) → ℝ≥0∞) (y, shift (s / L) ω)) =
        (shift (s / L) ⁻¹' {ω | (y,ω) ∈ N}).indicator 1 := by
      ext ω
      by_cases h : (y, shift (s / L) ω) ∈ N <;> simp [indicator,h]
    rw [this,lintegral_indicator_one hm]
    have L0 : (0:ℝ) ≤ L := Nat.cast_nonneg L
    refine (shift_measure (hNy y) _ (div_nonneg hs.1.le L0)).trans ?_
    gcongr
    exact hs.2
  refine (setLIntegral_mono' measurableSet_Ioc bound).trans ?_
  rw [setLIntegral_const,Real.volume_Ioc,sub_zero,ENNReal.ofReal_mul hS]
  apply le_of_eq; ring

/-- From lower bounds for the swept averages to lower bounds for probabilities. -/
theorem averaged (ν : Measure Y) [IsFiniteMeasure ν] {L : ℕ → ℕ} (hL : Tendsto L atTop atTop)
    {N : ℕ → Set (Y × (ℕ → ℝ))} (hN : ∀ i, MeasurableSet (N i)) {S : ℝ} (hS : 0 < S)
    {G : Set (ℕ → ℝ)} {a t : ℝ} (ha : 0 ≤ a) (ht : t ≤ model.real G)
    (h : ∀ ω ∈ G, ENNReal.ofReal a ≤ liminf (fun i => swept ν (L i) S (N i) ω) atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, a * t / S - ε < (∫⁻ y, model {ω | (y,ω) ∈ N i} ∂ν).toReal := by
  let F (ω : ℕ → ℝ) := liminf (fun i => swept ν (L i) S (N i) ω) atTop
  let I (i : ℕ) := ∫⁻ y, model {ω | (y,ω) ∈ N i} ∂ν
  have hI (i : ℕ) : I i ≠ ∞ := by
    refine ne_top_of_le_ne_top (measure_ne_top ν univ) ?_
    calc I i ≤ ∫⁻ y, 1 ∂ν := lintegral_mono fun y => prob_le_one
      _ = ν univ := by simp
  have mF : Measurable F := .liminf fun i => swept_measurable ν (hN i) (L i) S
  have low : ENNReal.ofReal (a*t) ≤ liminf (fun i => ∫⁻ ω, swept ν (L i) S (N i) ω ∂model) atTop := by
    refine le_trans ?_ (lintegral_liminf_le fun i => swept_measurable ν (hN i) (L i) S)
    refine le_trans ?_ (mul_meas_ge_le_lintegral mF (ENNReal.ofReal a))
    rw [ENNReal.ofReal_mul ha]
    gcongr
    refine (ENNReal.ofReal_le_ofReal ht).trans ?_
    rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact measure_mono h
  by_contra hn
  have fr := not_eventually.mp hn
  simp only [not_lt] at fr
  let v := a * t / S - ε
  have v0 : 0 ≤ v := by
    obtain ⟨i,hi⟩ := fr.exists
    exact ENNReal.toReal_nonneg.trans hi
  have av : S * v < a * t := by
    have : S * v = a * t - S * ε := by simp only [v]; field_simp
    rw [this]; linarith [mul_pos hS hε]
  have lim : Tendsto (fun i => S * Real.exp (pal*(S / L i)) * v) atTop (𝓝 (S * v)) := by
    have h1 : Tendsto (fun i => S / (L i:ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := S)).div_atTop (tendsto_natCast_atTop_atTop.comp hL)
    have h1' := h1.const_mul (pal:ℝ)
    rw [mul_zero] at h1'
    have h2 := (Real.continuous_exp.tendsto 0).comp h1'
    rw [Real.exp_zero] at h2
    simpa using (h2.const_mul S).mul_const v
  obtain ⟨m,hm1,hm2⟩ := exists_between av
  have m0 : 0 < a * t := lt_of_le_of_lt (mul_nonneg hS.le v0) av
  have up : liminf (fun i => ∫⁻ ω, swept ν (L i) S (N i) ω ∂model) atTop ≤ ENNReal.ofReal m := by
    apply liminf_le_of_frequently_le'
    refine (fr.and_eventually (lim.eventually_lt_const hm1)).mono ?_
    rintro i ⟨h1,h2⟩
    refine (swept_integral ν (hN i) (L i) hS.le).trans ?_
    have : ∫⁻ y, model {ω | (y,ω) ∈ N i} ∂ν = ENNReal.ofReal (I i).toReal :=
      (ENNReal.ofReal_toReal (hI i)).symm
    rw [this,← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans ?_ h2.le
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have := low.trans up
  rw [ENNReal.ofReal_le_ofReal_iff'] at this
  rcases this with h | h <;> linarith

end SignLaws
