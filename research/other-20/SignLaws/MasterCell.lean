import SignLaws.MasterJoin
import Hopkins.TCFinish

/-!
# Contours for any number of nodes, and the split into cells

Each node runs over its own loop. The unit cube is cut at the middle of each side, and
every piece is rescaled about one of two reflected points. The integral over the cube is
the sum of the integrals of the rescaled pieces over the whole space.
-/
noncomputable section
namespace SignLaws.Master
open Hopkins MeasureTheory OPAC038 Finset Filter Topology

variable {N : ℕ}

def cube (N : ℕ) : Measure (Fin N → ℝ) := Measure.pi (fun _ => unitInterval)

instance : IsProbabilityMeasure (cube N) := by unfold cube; infer_instance

theorem cube_product (f : Fin N → ℝ → ℂ) (h : ∀ i, Integrable (f i) unitInterval) :
    Integrable (fun x => ∏ i, f i (x i)) (cube N) ∧
    (∫ x, ∏ i, f i (x i) ∂cube N) = ∏ i, ∫ t, f i t ∂unitInterval := by
  letI : MeasureSpace ℝ := ⟨unitInterval⟩
  letI : SigmaFinite (volume : Measure ℝ) := inferInstanceAs (SigmaFinite unitInterval)
  exact ⟨Integrable.fintype_prod (f := f) h,
    integral_fintype_prod_eq_prod (E := fun _ => ℝ) (Fin N) f⟩

def loopNodes (C : Fin N → ℝ → ℂ) (x : Fin N → ℝ) (i : Fin N) : ℂˣ := contourUnit (C i) (x i)

def loopJac (C : Fin N → ℝ → ℂ) (x : Fin N → ℝ) : ℂ := ∏ i, logJac (C i) (x i)

theorem loop_rule {C : Fin N → ℝ → ℂ} (hw : ∀ i, OneTurn (C i))
    (hs : ∀ i, ContDiffOn ℝ 1 (C i) (Set.Icc 0 1)) :
    CoreMoments (cube N) (loopNodes C) (loopJac C) := by
  have h (u : Fin N → ℤ) := cube_product
    (fun i t => logJac (C i) t * (contourUnit (C i) t : ℂ) ^ u i)
    (fun i => ((hw i).coordinate_moment (hs i) (u i)).1)
  constructor
  · intro u
    simp only [loopJac,loopNodes,← Finset.prod_mul_distrib]
    exact (h u).1
  · intro u
    simp only [loopJac,loopNodes,← Finset.prod_mul_distrib]
    rw [(h u).2]
    have e (i : Fin N) := ((hw i).coordinate_moment (hs i) (u i)).2
    simp only [e]
    by_cases he : u = 0
    · simp [he]
    · rw [if_neg he]
      obtain ⟨i,hi⟩ := Function.ne_iff.mp he
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem cube_restrict : cube N = volume.restrict (Set.univ.pi fun _ : Fin N => Set.Ioc (0:ℝ) 1) := by
  unfold cube Hopkins.unitInterval
  rw [← Measure.restrict_pi_pi]
  rfl

theorem cube_ae : ∀ᵐ y ∂cube N, ∀ i, y i ∈ Set.Icc (0:ℝ) 1 := by
  rw [cube_restrict]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)] with y hy i
  exact Set.Ioc_subset_Icc_self (hy i (Set.mem_univ _))

/-- Two reflected points in the unit interval for every node. -/
structure Sides (side : Fin N → Bool → ℝ) : Prop where
  inside : ∀ j b, side j b ∈ Set.Ioo (0:ℝ) 1
  mirror : ∀ j, side j false = 1 - side j true
  apart : ∀ j, side j true ≠ 1/2

def cell (side : Fin N → Bool → ℝ) (σ : Fin N → Bool) : Set (Fin N → ℝ) :=
  {y | ∀ j, y j ∈ Set.Ioc (0:ℝ) 1 ∧ (y j < 1/2 ↔ side j (σ j) < 1/2)}

def spot (side : Fin N → Bool → ℝ) (v : Fin N → ℝ) (r : ℝ) (σ : Fin N → Bool) (x : Fin N → ℝ) :
    Fin N → ℝ := fun j => side j (σ j) + x j / v j / √r

theorem cell_measurable (side : Fin N → Bool → ℝ) (σ : Fin N → Bool) :
    MeasurableSet (cell side σ) := by
  have : cell side σ = ⋂ j, {y : Fin N → ℝ | y j ∈ Set.Ioc (0:ℝ) 1 ∧
      (y j < 1/2 ↔ side j (σ j) < 1/2)} := by ext; simp [cell]
  rw [this]
  refine MeasurableSet.iInter fun j => ?_
  have m : Measurable fun y : Fin N → ℝ => y j := measurable_pi_apply j
  refine (m measurableSet_Ioc).inter ?_
  by_cases h : side j (σ j) < 1/2
  · simp only [h,iff_true]
    exact m measurableSet_Iio
  · simp only [h,iff_false]
    exact (m measurableSet_Iio).compl

variable {side : Fin N → Bool → ℝ} {v : Fin N → ℝ} {r : ℝ}

theorem Sides.flip (h : Sides side) (j : Fin N) :
    (side j true < 1/2 ↔ ¬ side j false < 1/2) := by
  have a := h.mirror j
  have b := h.apart j
  constructor
  · intro c; rw [a]; linarith
  · intro c
    rw [a] at c
    rcases lt_or_gt_of_ne b with d | d
    · exact d
    · exact absurd (by linarith) c

theorem Sides.unique (h : Sides side) {y : Fin N → ℝ} (hy : ∀ j, y j ∈ Set.Ioc (0:ℝ) 1) :
    ∃! σ, y ∈ cell side σ := by
  classical
  have key (j : Fin N) : ∃! b, (y j < 1/2 ↔ side j b < 1/2) := by
    have f := h.flip j
    by_cases p : (y j < 1/2 ↔ side j true < 1/2)
    · refine ⟨true,p,fun b hb => ?_⟩
      cases b
      · exfalso; tauto
      · rfl
    · refine ⟨false,by tauto,fun b hb => ?_⟩
      cases b
      · rfl
      · exact absurd hb p
  choose s hs hu using key
  exact ⟨s,fun j => ⟨hy j,hs j⟩,fun t ht => funext fun j => hu j (t j) (ht j).2⟩

theorem Sides.near (h : Sides side) {σ : Fin N → Bool} {y : Fin N → ℝ} (hy : y ∈ cell side σ)
    (j : Fin N) : (y j - side j (σ j))^2 ≤ tcPeakSq (side j true) (y j) := by
  have a := h.mirror j
  have f := h.flip j
  have c := (hy j).2
  have sum (b : Bool) : side j (!b) = 1 - side j b := by
    cases b
    · simp [a]
    · simpa using a
  unfold tcPeakSq
  have main (b : Bool) (hb : y j < 1/2 ↔ side j b < 1/2) :
      (y j - side j b)^2 ≤ (y j - (1-side j b))^2 := by
    have : (y j - (1-side j b))^2 - (y j - side j b)^2 = (1-2*y j)*(1-2*side j b) := by ring
    have p : 0 ≤ (1-2*y j)*(1-2*side j b) := by
      by_cases q : y j < 1/2
      · have := hb.mp q
        exact mul_nonneg (by linarith) (by linarith)
      · have : ¬ side j b < 1/2 := fun w => q (hb.mpr w)
        push_neg at q this
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    linarith
  have m := main (σ j) c
  cases e : σ j
  · rw [e] at m
    rw [a] at m ⊢
    refine le_min ?_ le_rfl
    simpa using m
  · rw [e] at m
    exact le_min le_rfl m

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Rescaling about one point. -/
theorem spot_change (hv : ∀ j, 0 < v j) (hr : 0 < r) (σ : Fin N → Bool) (F : (Fin N → ℝ) → E) :
    (Integrable F ↔ Integrable (fun x => F (spot side v r σ x))) ∧
    (∫ y, F y) = (∏ j, v j * √r)⁻¹ • ∫ x, F (spot side v r σ x) := by
  let D := fun j => (v j * √r)⁻¹
  have sr := Real.sqrt_pos.mpr hr
  have D0 (j) : 0 < D j := inv_pos.mpr (mul_pos (hv j) sr)
  let A := Matrix.toLin' (Matrix.diagonal D)
  have det : (Matrix.diagonal D).det = (∏ j, v j * √r)⁻¹ := by
    rw [Matrix.det_diagonal,Finset.prod_inv_distrib]
  have dp : 0 < (Matrix.diagonal D).det := by
    rw [det]; exact inv_pos.mpr (prod_pos fun j _ => mul_pos (hv j) sr)
  have hm := Real.smul_map_diagonal_volume_pi dp.ne'
  have Ae (x : Fin N → ℝ) (j : Fin N) : A x j = x j / v j / √r := by
    change Matrix.toLin' (Matrix.diagonal D) x j = _
    rw [Matrix.toLin'_apply,Matrix.mulVec_diagonal,div_div,div_eq_inv_mul]
  have inj : Function.Injective A := by
    intro x y h
    funext j
    have := congrFun h j
    rw [Ae,Ae,div_left_inj' sr.ne',div_left_inj' (hv j).ne'] at this
    exact this
  have emb : MeasurableEmbedding A :=
    (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr inj)).measurableEmbedding
  let c : Fin N → ℝ := fun j => side j (σ j)
  have e (x : Fin N → ℝ) : spot side v r σ x = c + A x := by
    funext j; rw [Pi.add_apply,Ae]; rfl
  have q0 : ENNReal.ofReal |(Matrix.diagonal D).det| ≠ 0 := by
    rw [abs_of_pos dp]; exact (ENNReal.ofReal_pos.mpr dp).ne'
  constructor
  · have sh : Integrable F ↔ Integrable (fun x => F (c + x)) :=
      ⟨fun h => h.comp_add_left c,fun h => by simpa using h.comp_add_left (-c)⟩
    rw [sh]
    nth_rw 1 [← hm]
    rw [integrable_smul_measure q0 ENNReal.ofReal_ne_top,emb.integrable_map_iff]
    simp only [e]; rfl
  · rw [← integral_add_left_eq_self F c]
    nth_rw 1 [← hm]
    rw [integral_smul_measure,emb.integral_map,ENNReal.toReal_ofReal (abs_nonneg _),abs_of_pos dp,det]
    simp only [e]

/-- One rescaled piece, extended by zero. -/
def piece (side : Fin N → Bool → ℝ) (v : Fin N → ℝ) (r : ℝ) (σ : Fin N → Bool)
    (F : (Fin N → ℝ) → E) (x : Fin N → ℝ) : E :=
  (∏ j, v j * √r)⁻¹ • (cell side σ).indicator F (spot side v r σ x)

theorem split_cube (h : Sides side) (hv : ∀ j, 0 < v j) (hr : 0 < r) {F : (Fin N → ℝ) → E}
    (hF : Integrable F (cube N)) :
    (∀ σ, Integrable (piece side v r σ F)) ∧
    (∫ y, F y ∂cube N) = ∑ σ, ∫ x, piece side v r σ F x := by
  classical
  let Q := Set.univ.pi fun _ : Fin N => Set.Ioc (0:ℝ) 1
  have mQ : MeasurableSet Q := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  rw [cube_restrict] at hF ⊢
  have sub (σ) : cell side σ ⊆ Q := fun y hy j _ => (hy j).1
  have int (σ) : Integrable ((cell side σ).indicator F) :=
    (integrable_indicator_iff (cell_measurable side σ)).mpr (IntegrableOn.mono_set hF (sub σ))
  constructor
  · intro σ
    exact ((spot_change hv hr σ _).1.mp (int σ)).smul _
  · have e : Q.indicator F = fun y => ∑ σ, (cell side σ).indicator F y := by
      funext y
      by_cases hy : y ∈ Q
      · obtain ⟨σ,hσ,hu⟩ := h.unique fun j => hy j (Set.mem_univ j)
        rw [Set.indicator_of_mem hy,Finset.sum_eq_single σ]
        · rw [Set.indicator_of_mem hσ]
        · intro τ _ ht
          exact Set.indicator_of_not_mem (fun hm => ht (hu τ hm)) _
        · intro h; exact absurd (Finset.mem_univ σ) h
      · rw [Set.indicator_of_not_mem hy]
        exact (Finset.sum_eq_zero fun σ _ =>
          Set.indicator_of_not_mem (fun hm => hy (sub σ hm)) _).symm
    rw [← integral_indicator mQ,e,integral_finset_sum _ (fun σ _ => int σ)]
    refine sum_congr rfl fun σ _ => ?_
    rw [(spot_change (side := side) hv hr σ _).2,← integral_smul]
    rfl

theorem piece_norm (hv : ∀ j, 0 < v j) (hr : 0 < r) (σ : Fin N → Bool) (F : (Fin N → ℝ) → E)
    (x : Fin N → ℝ) : piece side v r σ (fun y => ‖F y‖) x = ‖piece side v r σ F x‖ := by
  have p : 0 < (∏ j, v j * √r)⁻¹ :=
    inv_pos.mpr (prod_pos fun j _ => mul_pos (hv j) (Real.sqrt_pos.mpr hr))
  unfold piece
  rw [norm_smul,Real.norm_of_nonneg p.le,norm_indicator_eq_indicator_norm]
  rfl

theorem split_norm (h : Sides side) (hv : ∀ j, 0 < v j) (hr : 0 < r) {F : (Fin N → ℝ) → E}
    (hF : Integrable F (cube N)) :
    (∫ y, ‖F y‖ ∂cube N) = ∑ σ, ∫ x, ‖piece side v r σ F x‖ := by
  rw [(split_cube h hv hr hF.norm).2]
  simp only [piece_norm hv hr]
end

theorem spot_mem {R : ℕ → ℝ} (h : Sides side) (hR : Tendsto R atTop atTop) (σ : Fin N → Bool)
    (x : Fin N → ℝ) : ∀ᶠ i in atTop, spot side v (R i) σ x ∈ cell side σ := by
  refine eventually_all.mpr fun j => ?_
  have s : Tendsto (fun i => √(R i)) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    exact (hR.eventually (eventually_ge_atTop (b^2))).mono fun _ h => Real.le_sqrt_of_sq_le h
  have l : Tendsto (fun i => spot side v (R i) σ x j) atTop (𝓝 (side j (σ j))) := by
    simpa only [spot,add_zero] using (s.const_div_atTop (x j / v j)).const_add (side j (σ j))
  have ne : side j (σ j) ≠ 1/2 := by
    have a := h.apart j
    cases σ j
    · rw [h.mirror j]; intro q; exact a (by linarith)
    · exact a
  filter_upwards [l.eventually (isOpen_Ioo.mem_nhds (h.inside j (σ j))),
    (l.eventually (if c : side j (σ j) < 1/2 then
      (eventually_lt_nhds c).mono (fun s hs => (iff_true_right c).mpr hs)
      else (eventually_gt_nhds (lt_of_le_of_ne (not_lt.mp c) ne.symm)).mono
        (fun s hs => (iff_false_right c).mpr (not_lt.mpr hs.le))))] with i a b
  exact ⟨⟨a.1,a.2.le⟩,b⟩

end SignLaws.Master
