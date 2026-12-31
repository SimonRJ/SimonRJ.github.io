import SignLaws.Average
import SignLaws.Circle
import SignLaws.Sides

/-!
# Every level between one half and one

For a fixed ratio `q` and large `L` the probability of a negative sign moves from almost
one, when `j` is much larger than `L`, to at most about one half for a suitable `j` of
the order of `L`. It changes by a small amount when `j` changes by one. So it comes
close to every number between one half and one.
-/
noncomputable section
open Filter Topology Set Hopkins MeasureTheory
open scoped ENNReal
namespace SignLaws
variable [Palette]

/-- The conclusion of `moving_pair` for one sample. -/
def Turning (q : ℕ) (ω : ℕ → ℝ) (θ A κ τ : ℝ) : Prop :=
  0 < θ ∧ θ < Real.pi ∧ κ ≠ 0 ∧ τ ≠ 0 ∧
    ∀ (L j : ℕ → ℕ) (b s : ℝ), 0 ≤ s → Tendsto L atTop atTop → Tendsto j atTop atTop →
      Tendsto (fun i => (L i:ℝ) / j i) atTop (𝓝 b) →
      ∃ α β : ℕ → ℝ, Tendsto (fun i => (L i:ℝ) * (α i - θ)) atTop (𝓝 (b*A + b*κ + τ*s)) ∧
        Tendsto (fun i => (L i:ℝ) * (β i - θ)) atTop (𝓝 (b*A + τ*s)) ∧
        ∀ᶠ i in atTop, PairAt (exponentialX (shift (s / L i) ω)) q (j i)
          (Real.cos (α i)) (Real.cos (β i))

theorem model_ae_first : ∀ᵐ ω ∂model, ω (pal*1) ∈ Ioc (0:ℝ) 1 := by
  have hE : MeasurableSet {ω : ℕ → ℝ | ω (pal*1) ∉ Ioc (0:ℝ) 1} :=
    ((measurable_pi_apply (pal*1)) measurableSet_Ioc).compl
  have := ae_of_resample_at (pal*1) hE (Eventually.of_forall fun ω => by
    have : {u : ℝ | u ∈ Ioc (0:ℝ) 1 ∧ Function.update ω (pal*1) u ∈ {ω : ℕ → ℝ | ω (pal*1) ∉ Ioc (0:ℝ) 1}} = ∅ := by
      ext u
      simp only [mem_setOf_eq,Function.update_self,mem_empty_iff_false,iff_false,not_and,not_not]
      exact id
    rw [this]; exact countable_empty)
  filter_upwards [this] with ω h
  simpa using h

/-- Some ratio works for samples of probability close to one. -/
theorem good_ratio {t : ℝ} (ht : t < 1) :
    ∃ q ≥ 1, t < model.real {ω | ∃ θ A κ τ, Turning q ω θ A κ τ} := by
  have h0 : t < model.real Set.univ := by rwa [measureReal_univ_eq_one]
  have := eventual_lower (E := fun q => {ω | ∃ θ A κ τ, Turning q ω θ A κ τ}) h0 (by
    filter_upwards [peaks_of_oscillation path_oscillation,ae_boundedX,model_ae_first,
      model_ae_generic] with ω hp hω h1 hg
    intro _
    filter_upwards [hp,eventually_gt_atTop 0] with q hq q0
    obtain ⟨u,hu⟩ := hq
    obtain ⟨z,hz⟩ := hu.witness
    obtain ⟨n0,im0,_,crit⟩ := hz.data
    rw [Complex.ofReal_natCast] at crit
    obtain ⟨d0,d1,d2⟩ := hg q q0 z (mem_ball_zero_iff.mpr n0) im0 crit
    exact moving_pair hω h1 q0 hz d0 d1 d2)
  obtain ⟨q,hq,h⟩ := ((eventually_ge_atTop 1).and this).exists
  exact ⟨q,hq,h⟩

variable {q : ℕ} {ω : ℕ → ℝ} {θ A κ τ : ℝ}

/-- One sign at a fixed limit `b` along a sequence with convergent phase. -/
theorem side_liminf (h : Turning q ω θ A κ τ) {L j : ℕ → ℕ} {b X S : ℝ}
    (hL : Tendsto L atTop atTop) (hj : Tendsto j atTop atTop)
    (hb : Tendsto (fun i => (L i:ℝ) / j i) atTop (𝓝 b)) (hX : PhaseTo L θ X) (neg : Bool)
    {T : ℕ → Set (ℕ → ℝ)} (hT : ∀ i, MeasurableSet (T i))
    (sub : ∀ i, Side neg q (L i) (j i) ⊆ T i) :
    V neg A κ τ X S b ≤ liminf (fun i => ∫⁻ s in Ioc (0:ℝ) S,
      (T i).indicator (1 : (ℕ → ℝ) → ℝ≥0∞) (shift (s / L i) ω)) atTop := by
  have m (i : ℕ) : Measurable (fun s : ℝ =>
      (T i).indicator (1 : (ℕ → ℝ) → ℝ≥0∞) (shift (s / L i) ω)) := by
    have a : Measurable (fun s : ℝ => shift (s / L i) ω) :=
      Measurable.comp (g := fun p : ℝ × (ℕ → ℝ) => shift p.1 p.2) (f := fun s : ℝ => (s / L i,ω))
        measurable_shift ((measurable_id.div_const _).prodMk measurable_const)
    exact Measurable.comp (measurable_one.indicator (hT i)) a
  refine le_trans ?_ (lintegral_liminf_le m)
  have e : V neg A κ τ X S b = ∫⁻ s in Ioc (0:ℝ) S,
      {s | Hits neg A κ τ X b s}.indicator (1 : ℝ → ℝ≥0∞) s := by
    rw [lintegral_indicator_one (hits_measurable_at neg b),
      Measure.restrict_apply (hits_measurable_at neg b),inter_comm,V]
  rw [e]
  refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
  by_cases hit : Hits neg A κ τ X b s
  · rw [indicator_of_mem (show s ∈ {s | Hits neg A κ τ X b s} from hit),Pi.one_apply]
    apply le_liminf_of_le (by isBoundedDefault)
    obtain ⟨h0,h1,_,_,mv⟩ := h
    obtain ⟨α,β,ha,hc,hp⟩ := mv L j b s hs.1.le hL hj hb
    have hin : ∀ᶠ i in atTop, shift (s / L i) ω ∈ Side neg q (L i) (j i) := by
      cases neg
      · filter_upwards [hp,product_positive (Real.sin_pos_of_pos_of_lt_pi h0 h1) hL hX ha hc
          (by simpa [Hits,pair] using hit)] with i a c
        exact ⟨_,_,a,by simpa using c⟩
      · filter_upwards [hp,product_negative (Real.sin_pos_of_pos_of_lt_pi h0 h1) hL hX ha hc
          (by simpa [Hits,pair] using hit)] with i a c
        exact ⟨_,_,a,by simpa using c⟩
    filter_upwards [hin] with i hi
    rw [indicator_of_mem (sub i hi),Pi.one_apply]
  · rw [indicator_of_not_mem (show s ∉ {s | Hits neg A κ τ X b s} from hit)]
    exact zero_le _

theorem liminf_superadd (f g : ℕ → ℝ≥0∞) :
    liminf f atTop + liminf g atTop ≤ liminf (fun i => f i + g i) atTop := by
  simp only [liminf_eq_iSup_iInf_of_nat]
  rw [ENNReal.iSup_add_iSup_of_monotone]
  · refine iSup_mono fun n => ?_
    refine le_iInf₂ fun i hi => ?_
    exact add_le_add (iInf₂_le i hi) (iInf₂_le i hi)
  · intro m n h
    exact le_iInf₂ fun i hi => iInf₂_le i (h.trans hi)
  · intro m n h
    exact le_iInf₂ fun i hi => iInf₂_le i (h.trans hi)

/-- Two events at once, indexed by the sign. -/
private def both (T : Bool → Set (ℕ → ℝ)) : Set (Bool × (ℕ → ℝ)) := {p | p.2 ∈ T p.1}

private theorem both_measurable {T : Bool → Set (ℕ → ℝ)} (hT : ∀ c, MeasurableSet (T c)) :
    MeasurableSet (both T) := by
  have : both T = ⋃ c : Bool, ({c} : Set Bool) ×ˢ T c := by
    ext ⟨c,ω⟩; simp [both]
  rw [this]
  exact MeasurableSet.iUnion fun c => (measurableSet_singleton c).prod (hT c)

private theorem swept_both (T : Bool → Set (ℕ → ℝ)) (L : ℕ) (S : ℝ) (ω : ℕ → ℝ) :
    swept Measure.count L S (both T) ω =
      (∫⁻ s in Ioc (0:ℝ) S, (T true).indicator (1 : (ℕ → ℝ) → ℝ≥0∞) (shift (s / L) ω)) +
      ∫⁻ s in Ioc (0:ℝ) S, (T false).indicator (1 : (ℕ → ℝ) → ℝ≥0∞) (shift (s / L) ω) := by
  unfold swept
  rw [lintegral_count,tsum_bool,add_comm]
  rfl

private theorem two_events {t : ℝ} (ht : t ≤ model.real {ω | ∃ θ A κ τ, Turning q ω θ A κ τ})
    {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) {T : ℕ → Bool → Set (ℕ → ℝ)}
    (hT : ∀ i c, MeasurableSet (T i c))
    (h : ∀ ω θ A κ τ, Turning q ω θ A κ τ → ∀ φ : ℕ → ℕ, StrictMono φ → ∀ X,
      PhaseTo (L ∘ φ) θ X → ENNReal.ofReal 1 ≤
        liminf (fun i => ∫⁻ s in Ioc (0:ℝ) 1, (T (φ i) true).indicator
          (1 : (ℕ → ℝ) → ℝ≥0∞) (shift (s / L (φ i)) ω)) atTop +
        liminf (fun i => ∫⁻ s in Ioc (0:ℝ) 1, (T (φ i) false).indicator
          (1 : (ℕ → ℝ) → ℝ≥0∞) (shift (s / L (φ i)) ω)) atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, t - ε < model.real (T i true) + model.real (T i false) := by
  have := averaged (Measure.count : Measure Bool) hL (N := fun i => both (T i))
    (fun i => both_measurable (hT i)) one_pos (a := 1) one_pos.le ht (by
      rintro ω ⟨θ,A,κ,τ,hω⟩
      apply le_liminf_of_subseq
      intro φ hφ
      obtain ⟨ψ,hψ,X,hX⟩ := exists_phase (L ∘ φ) θ
      refine ⟨ψ,hψ,(h ω θ A κ τ hω (φ ∘ ψ) (hφ.comp hψ) X hX).trans ?_⟩
      refine le_trans ?_ (le_of_eq (congrArg (fun f => liminf f atTop)
        (funext fun i => (swept_both (T (φ (ψ i))) (L (φ (ψ i))) 1 ω).symm)))
      exact liminf_superadd _ _) hε
  filter_upwards [this] with i hi
  rw [lintegral_count,tsum_bool,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hi
  change _ < model.real (T i false) + model.real (T i true) at hi
  linarith

/-- Both signs together, for two parameters with the same limit of `L/j`. -/
theorem both_signs {t : ℝ} (ht : t ≤ model.real {ω | ∃ θ A κ τ, Turning q ω θ A κ τ})
    {L j j' : ℕ → ℕ} {b : ℝ} (hL : Tendsto L atTop atTop) (hj : Tendsto j atTop atTop)
    (hj' : Tendsto j' atTop atTop) (hb : Tendsto (fun i => (L i:ℝ) / j i) atTop (𝓝 b))
    (hb' : Tendsto (fun i => (L i:ℝ) / j' i) atTop (𝓝 b)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, t - ε <
      model.real (Side true q (L i) (j i)) + model.real (Side false q (L i) (j' i)) := by
  let T (i : ℕ) (c : Bool) := toMeasurable model (Side c q (L i) (if c then j i else j' i))
  have := two_events ht hL (T := T) (fun i c => measurableSet_toMeasurable _ _) (by
    intro ω θ A κ τ hω φ hφ X hX
    have p := hφ.tendsto_atTop
    refine (V_total (A := A) (κ := κ) (X := X) hω.2.2.2.1 b).trans (add_le_add ?_ ?_)
    · exact side_liminf hω (hL.comp p) (hj.comp p) (hb.comp p) hX true
        (fun i => measurableSet_toMeasurable _ _) (fun i => subset_toMeasurable _ _)
    · exact side_liminf hω (hL.comp p) (hj'.comp p) (hb'.comp p) hX false
        (fun i => measurableSet_toMeasurable _ _) (fun i => subset_toMeasurable _ _)) hε
  filter_upwards [this] with i hi
  simpa only [T,measureReal_def,measure_toMeasurable,if_true,Bool.false_eq_true,if_false] using hi

/-- If `L/j` tends to zero, almost all signs are negative. -/
theorem all_negative {t : ℝ} (ht : t ≤ model.real {ω | ∃ θ A κ τ, Turning q ω θ A κ τ})
    {L j : ℕ → ℕ} (hL : Tendsto L atTop atTop) (hj : Tendsto j atTop atTop)
    (hb : Tendsto (fun i => (L i:ℝ) / j i) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, t - ε < model.real (Side true q (L i) (j i)) := by
  let T (i : ℕ) (c : Bool) := if c then toMeasurable model (Side true q (L i) (j i)) else ∅
  have hT (i : ℕ) (c : Bool) : MeasurableSet (T i c) := by
    cases c
    · exact MeasurableSet.empty
    · exact measurableSet_toMeasurable _ _
  have := two_events ht hL (T := T) hT (by
    intro ω θ A κ τ hω φ hφ X hX
    have p := hφ.tendsto_atTop
    refine le_trans ?_ (self_le_add_right _ _)
    exact (V_zero (A := A) (κ := κ) (X := X) hω.2.2.2.1).trans
      (side_liminf hω (hL.comp p) (hj.comp p) (hb.comp p) hX true
        (fun i => measurableSet_toMeasurable _ _) (fun i => subset_toMeasurable _ _))) hε
  filter_upwards [this] with i hi
  simpa only [T,measureReal_def,measure_toMeasurable,if_true,Bool.false_eq_true,if_false,
    measure_empty,ENNReal.toReal_zero,add_zero] using hi

/-- Positive signs for the size parameter `j = ⌈L/b⌉`, as a set of pairs `(b,ω)`. -/
private def along (q L : ℕ) : Set (ℝ × (ℕ → ℝ)) :=
  {p | p.2 ∈ toMeasurable model (Side false q L ⌈p.1⁻¹ * L⌉₊)}

private theorem along_measurable (q L : ℕ) : MeasurableSet (along q L) := by
  have : along q L = ⋃ j : ℕ, {b : ℝ | ⌈b⁻¹ * L⌉₊ = j} ×ˢ
      toMeasurable model (Side false q L j) := by
    ext ⟨b,ω⟩; simp [along]
  rw [this]
  refine MeasurableSet.iUnion fun j => MeasurableSet.prod ?_ (measurableSet_toMeasurable _ _)
  have m1 : Measurable (fun x : ℝ => ⌈x⌉₊) := Nat.ceil_mono.measurable
  have m2 : Measurable (fun b : ℝ => b⁻¹ * (L:ℝ)) := measurable_inv.mul_const _
  exact (m1.comp m2) (measurableSet_singleton j)

private theorem along_liminf (h : Turning q ω θ A κ τ) {M K : ℝ} (M0 : 0 < M)
    (h1 : Real.pi/|κ| ≤ K) (h2 : |Real.pi/|κ| * A/τ| ≤ K) :
    ENNReal.ofReal ((M*(M-K) - K*M)/2) ≤
      liminf (fun L => swept (volume.restrict (Ioc 0 M)) L M (along q L) ω) atTop := by
  apply le_liminf_of_subseq
  intro φ hφ
  obtain ⟨ψ,hψ,X,hX⟩ := exists_phase φ θ
  refine ⟨ψ,hψ,?_⟩
  let r : ℕ → ℕ := φ ∘ ψ
  have p : Tendsto r atTop atTop := (hφ.comp hψ).tendsto_atTop
  refine (V_average (X := X) h.2.2.1 h.2.2.2.1 M0.le M0.le h1 h2).trans ?_
  let F (i : ℕ) (b : ℝ) : ℝ≥0∞ := ∫⁻ s in Ioc (0:ℝ) M,
    (along q (r i)).indicator (1 : ℝ × (ℕ → ℝ) → ℝ≥0∞) (b, shift (s / (r i)) ω)
  have ms (i : ℕ) : Measurable (F i) := by
    have := (swept_measurable_aux (along_measurable q (r i)) (r i)).lintegral_prod_right'
      (ν := volume.restrict (Ioc 0 M))
    exact Measurable.comp (f := fun b : ℝ => (ω,b)) this measurable_prodMk_left
  change _ ≤ liminf (fun i => ∫⁻ b in Ioc 0 M, F i b) atTop
  refine le_trans ?_ (lintegral_liminf_le ms)
  refine setLIntegral_mono' measurableSet_Ioc fun b hb => ?_
  have b0 : 0 < b := hb.1
  have pr : Tendsto (fun i => (r i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp p
  have c1 := (tendsto_nat_ceil_mul_div_atTop (R := ℝ) (inv_nonneg.mpr b0.le)).comp pr
  have c2 := c1.inv₀ (inv_ne_zero b0.ne')
  rw [inv_inv] at c2
  refine side_liminf h p (j := fun i => ⌈b⁻¹ * (r i:ℝ)⌉₊) ?_ ?_ hX false
    (T := fun i => toMeasurable model (Side false q (r i) ⌈b⁻¹ * (r i:ℝ)⌉₊))
    (fun i => measurableSet_toMeasurable _ _) (fun i => subset_toMeasurable _ _)
  · exact tendsto_nat_ceil_atTop.comp (pr.const_mul_atTop (inv_pos.mpr b0))
  · refine c2.congr fun i => ?_
    simp only [Function.comp_apply,inv_div]

/-- For every large `L` some `j` of the order of `L` gives almost half positive signs. -/
theorem half_positive {t : ℝ} (ht : t < model.real {ω | ∃ θ A κ τ, Turning q ω θ A κ τ})
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ L : ℕ in atTop, ∃ j : ℕ, (L:ℝ) / j ≤ M ∧ 1 ≤ j ∧
      t/2 - ε < model.real (Side false q L j) := by
  let W (K : ℕ) : Set (ℕ → ℝ) := {ω | ∃ θ A κ τ, Turning q ω θ A κ τ ∧
    Real.pi/|κ| ≤ K ∧ |Real.pi/|κ| * A/τ| ≤ K}
  have hW := eventual_lower (E := W) ht (Eventually.of_forall (by
    rintro ω ⟨θ,A,κ,τ,h⟩
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.pi/|κ|),
      tendsto_natCast_atTop_atTop.eventually_ge_atTop |Real.pi/|κ| * A/τ|] with K h1 h2
    exact ⟨θ,A,κ,τ,h,h1,h2⟩))
  obtain ⟨K,hK⟩ := hW.exists
  have K0 : (0:ℝ) ≤ K := Nat.cast_nonneg K
  let M : ℝ := max 1 (max (4*K) (2*K*t/ε))
  have M1 : 1 ≤ M := le_max_left _ _
  have M2 : 4*K ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have M3 : 2*K*t ≤ M*ε := by
    have : 2*K*t/ε ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    rwa [div_le_iff₀ hε] at this
  have M0 : 0 < M := one_pos.trans_le M1
  refine ⟨M,M1,?_⟩
  have a0 : 0 ≤ (M*(M-K) - K*M)/2 := by nlinarith
  have := averaged (volume.restrict (Ioc 0 M)) (L := fun i => i) tendsto_id
    (fun L => along_measurable q L) M0 (G := W K) (a := (M*(M-K) - K*M)/2) a0 hK.le
    (by rintro ω ⟨θ,A,κ,τ,hω,h1,h2⟩; exact along_liminf hω M0 h1 h2)
    (show 0 < M*(ε/2) by positivity)
  filter_upwards [this,eventually_ge_atTop 1] with L hL L1
  by_contra! hno
  have bd : ∫⁻ b in Ioc 0 M, model {ω | (b,ω) ∈ along q L} ≤
      ENNReal.ofReal (max 0 (t/2-ε)) * ENNReal.ofReal M := by
    have : ∫⁻ _ in Ioc (0:ℝ) M, ENNReal.ofReal (max 0 (t/2-ε)) =
        ENNReal.ofReal (max 0 (t/2-ε)) * ENNReal.ofReal M := by
      rw [setLIntegral_const,Real.volume_Ioc,sub_zero]
    rw [← this]
    refine setLIntegral_mono' measurableSet_Ioc fun b hb => ?_
    change model (toMeasurable model (Side false q L ⌈b⁻¹ * L⌉₊)) ≤ _
    rw [measure_toMeasurable]
    have Lp : (0:ℝ) < L := by positivity
    have cp : 0 < b⁻¹ * L := mul_pos (inv_pos.mpr hb.1) Lp
    have cpos : 1 ≤ ⌈b⁻¹ * L⌉₊ := Nat.ceil_pos.mpr cp
    have h1 : (L:ℝ) / (⌈b⁻¹ * L⌉₊ : ℝ) ≤ M := by
      rw [div_le_iff₀ (by exact_mod_cast cpos)]
      have := Nat.le_ceil (b⁻¹ * (L:ℝ))
      calc (L:ℝ) = b * (b⁻¹ * L) := by field_simp [hb.1.ne']
        _ ≤ M * _ := mul_le_mul hb.2 this cp.le M0.le
    have := hno _ h1 cpos
    rw [← ENNReal.ofReal_toReal (measure_ne_top model _)]
    exact ENNReal.ofReal_le_ofReal (this.trans (le_max_right _ _))
  have bd' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) bd
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (le_max_left _ _),ENNReal.toReal_ofReal M0.le] at bd'
  have hh := hL.trans_le bd'
  have e : (M*(M-K) - K*M)/2 * t / M = (M - 2*K)/2 * t := by field_simp; ring
  rw [e] at hh
  rcases le_total 0 (t/2-ε) with h | h
  · rw [max_eq_right h] at hh; nlinarith
  · have v0 : 0 ≤ t/2-ε := by
      have L0 : (L:ℝ) ≠ 0 := by positivity
      exact ENNReal.toReal_nonneg.trans (hno L (by rw [div_self L0]; exact M1) L1)
    have te : t = 2*ε := by linarith
    rw [max_eq_left h,zero_mul,te] at hh
    nlinarith

private theorem crossing {p : ℕ → Prop} {m n : ℕ} (h : m ≤ n) (pm : p m) (pn : ¬ p n) :
    ∃ k, m ≤ k ∧ p k ∧ ¬ p (k+1) := by
  by_contra! hh
  have : ∀ k, m ≤ k → p k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact pm
    | succ k hk ih => exact hh k hk ih
  exact pn (this n h)

/-- A sequence of numbers passes every value between two of its terms in one step. -/
private theorem passes (f : ℕ → ℝ) {a : ℝ} {m n : ℕ} (hm : f m ≤ a) (hn : a ≤ f n) :
    ∃ k k', min m n ≤ k ∧ min m n ≤ k' ∧ k ≤ k'+1 ∧ k' ≤ k+1 ∧ f k ≤ a ∧ a ≤ f k' := by
  by_cases e : f n ≤ a
  · exact ⟨n,n,min_le_right _ _,min_le_right _ _,by omega,by omega,e,hn⟩
  rcases le_total m n with h | h
  · obtain ⟨k,h1,h2,h3⟩ := crossing (p := fun k => f k ≤ a) h hm e
    exact ⟨k,k+1,by omega,by omega,by omega,by omega,h2,(not_le.mp h3).le⟩
  · obtain ⟨k,h1,h2,h3⟩ := crossing (p := fun k => ¬ f k ≤ a) h e (not_not.mpr hm)
    exact ⟨k+1,k,by omega,by omega,by omega,by omega,not_not.mp h3,(not_le.mp h2).le⟩

/-- Neighbouring values of `j` have nearly complementary events. -/
theorem neighbours {t : ℝ} (ht : t ≤ model.real {ω | ∃ θ A κ τ, Turning q ω θ A κ τ})
    (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ j j' : ℕ, 1 ≤ j → (L:ℝ) / j ≤ M → j ≤ j'+1 → j' ≤ j+1 →
      t - ε < model.real (Side true q L j) + model.real (Side false q L j') := by
  by_contra hn
  obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  push_neg at hbad
  choose j j' h1 hM ha hb hs using hbad
  have hL := hφ.tendsto_atTop
  have hL' : Tendsto (fun i => (φ i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hL
  have M0 : 0 ≤ M := (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans (hM 0)
  have jr : Tendsto (fun i => (j i:ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun i => ?_) (hL'.atTop_div_const (show 0 < M+1 by linarith))
    have p : (0:ℝ) < j i := by exact_mod_cast h1 i
    have := hM i
    rw [div_le_iff₀ p] at this
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hj : Tendsto j atTop atTop := tendsto_natCast_atTop_iff.mp jr
  have hj' : Tendsto j' atTop atTop :=
    tendsto_atTop_mono (fun i => (by have := ha i; omega : j i - 1 ≤ j' i))
      ((tendsto_sub_atTop_nat 1).comp hj)
  obtain ⟨b,_,ψ,hψ,lim⟩ := (isCompact_Icc (a := (0:ℝ)) (b := M)).tendsto_subseq
    (x := fun i => (φ i:ℝ) / j i)
    (fun i => ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),hM i⟩)
  have p := hψ.tendsto_atTop
  have ratio : Tendsto (fun i => (j' i:ℝ) / j i) atTop (𝓝 1) := by
    have small : Tendsto (fun i => ((j' i:ℝ) - j i) / j i) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun i => ?_) (tendsto_inv_atTop_zero.comp jr)
      have p : (0:ℝ) < j i := by exact_mod_cast h1 i
      rw [norm_div,Real.norm_of_nonneg p.le,div_eq_mul_inv]
      refine mul_le_of_le_one_left (inv_nonneg.mpr p.le) ?_
      have a1 : (j i:ℝ) ≤ j' i + 1 := by exact_mod_cast ha i
      have a2 : (j' i:ℝ) ≤ j i + 1 := by exact_mod_cast hb i
      rw [Real.norm_eq_abs,abs_le]; constructor <;> linarith
    have := small.const_add 1
    rw [add_zero] at this
    refine this.congr fun i => ?_
    have p : (j i:ℝ) ≠ 0 := by have := h1 i; positivity
    field_simp
  have lim' : Tendsto (fun i => ((φ ∘ ψ) i:ℝ) / (j' ∘ ψ) i) atTop (𝓝 b) := by
    have := lim.div (ratio.comp p) one_ne_zero
    rw [div_one] at this
    refine this.congr fun i => ?_
    have p : (j (ψ i):ℝ) ≠ 0 := by have := h1 (ψ i); positivity
    simp only [Pi.div_apply,Function.comp_apply]
    rw [div_div_div_cancel_right₀ p]
  obtain ⟨i,hi⟩ := (both_signs ht (hL.comp p) (hj.comp p) (hj'.comp p) lim lim' hε).exists
  exact absurd hi (not_lt.mpr (hs (ψ i)))

/-- Every level above one half is reached up to a small error, with few zeros. -/
theorem level
    (total : ∀ {q L j : ℕ}, 1 ≤ q → 3 ≤ L → 2 ≤ j →
      model.real (Side true q L j) + model.real (Side false q L j) ≤ 1)
    {a : ℝ} (h0 : 1/2 < a) (h1 : a < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ q ≥ 1, ∃ L ≥ 3, ∃ j ≥ 2, |model.real (Side true q L j) - a| < ε ∧
      1 - ε < model.real (Side true q L j) + model.real (Side false q L j) := by
  let δ := min (ε/4) (min ((1-a)/4) ((a-1/2)/4))
  have d0 : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have d1 : δ ≤ ε/4 := min_le_left _ _
  have d2 : δ ≤ (1-a)/4 := (min_le_right _ _).trans (min_le_left _ _)
  have d3 : δ ≤ (a-1/2)/4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨q,hq,hS⟩ := good_ratio (show 1-δ < 1 by linarith)
  obtain ⟨M,M1,hM⟩ := half_positive hS d0
  have start := all_negative (q := q) hS.le (L := fun i => i) (j := fun i => i^2) tendsto_id
    (tendsto_pow_atTop two_ne_zero) (by
      refine tendsto_inverse_atTop_nhds_zero_nat.congr fun i => ?_
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp
      · have : (i:ℝ) ≠ 0 := by positivity
        push_cast; field_simp; ring) d0
  obtain ⟨L,⟨j,jM,j1,hj⟩,hs,hn,hL⟩ := (hM.and (start.and ((neighbours hS.le M d0).and
    ((eventually_ge_atTop 3).and
      (tendsto_natCast_atTop_atTop.eventually_gt_atTop (2*M)))))).exists
  obtain ⟨L3,L2⟩ := hL
  have Lp : (0:ℝ) < L := by positivity
  have M0 : 0 < M := by linarith
  have low (k : ℕ) (hk : min j (L^2) ≤ k) : 2 ≤ k ∧ (L:ℝ)/k ≤ M := by
    have base : (L:ℝ) ≤ M * (min j (L^2) : ℕ) := by
      rcases le_total j (L^2) with h | h
      · rw [min_eq_left h]
        rwa [div_le_iff₀ (by exact_mod_cast j1)] at jM
      · rw [min_eq_right h]; push_cast
        have : (1:ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
        nlinarith
    have hk' : ((min j (L^2) : ℕ):ℝ) ≤ k := by exact_mod_cast hk
    have : (L:ℝ) ≤ M * k := base.trans (mul_le_mul_of_nonneg_left hk' M0.le)
    have k2 : (2:ℝ) < k := by
      by_contra! c
      have := mul_le_mul_of_nonneg_left c M0.le
      linarith
    exact ⟨by exact_mod_cast k2.le,by rwa [div_le_iff₀ (by linarith)]⟩
  have one (k : ℕ) (h2 : 2 ≤ k) := total hq L3 h2
  have fm : model.real (Side true q L j) ≤ a := by
    have := one j (low j (min_le_left _ _)).1
    linarith
  have fn : a ≤ model.real (Side true q L (L^2)) := by
    have : 1 - δ - δ < model.real (Side true q L (L^2)) := hs
    linarith
  obtain ⟨k,k',hk,hk',k1,k2,ha,hb⟩ := passes (fun j => model.real (Side true q L j)) fm fn
  obtain ⟨b1,b2⟩ := low k hk
  obtain ⟨c1,c2⟩ := low k' hk'
  have s1 := hn k k' (by omega) b2 k1 k2
  have s2 := hn k k (by omega) b2 (by omega) (by omega)
  have s3 := one k' c1
  refine ⟨q,hq,L,L3,k,b1,?_,by linarith⟩
  rw [abs_lt]
  constructor <;> linarith

end SignLaws
