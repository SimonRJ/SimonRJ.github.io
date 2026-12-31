import Hopkins.TCIdealContour
import Hopkins.TCReduction

/-!
# Uniform quadratic bounds for the actual eight-variable contour

The two affine motions are independent, with jointly fixed bounds on
the annulus, the logarithmic Jacobian and the rate of quadratic decay.
The loss is the sum of squared distances to the nearer saddle parameters.
-/

noncomputable section
namespace Hopkins
open Filter Topology Set MeasureTheory OPAC038 OPAC038.Singletons
open scoped ComplexConjugate

def tcPick {α : Type*} (a b : α) (i : Fin 8) := if i.val < 2 then a else b

def tcBoxDist (t s : ℝ) (x : Fin 8 → ℝ) := ∑ i, tcPeakSq (tcPick t s i) (x i)

def tcBox (t s ε : ℝ) : Set (Fin 8 → ℝ) :=
  {x | ∀ i, tcPeakSq (tcPick t s i) (x i) < ε^2}

theorem tcBox_measurable (t s ε : ℝ) : MeasurableSet (tcBox t s ε) := by
  have he : tcBox t s ε = ⋂ i, {x : Fin 8 → ℝ | tcPeakSq (tcPick t s i) (x i) < ε^2} := by
    ext x
    simp [tcBox]
  rw [he]
  exact MeasurableSet.iInter (fun i => (isOpen_lt
    (show Continuous (fun x : Fin 8 → ℝ => tcPeakSq (tcPick t s i) (x i)) by
      unfold tcPeakSq; fun_prop) continuous_const).measurableSet)

theorem tcBox_dist {t s ε : ℝ} {x : Fin 8 → ℝ} (hx : x ∉ tcBox t s ε) :
    ε^2 ≤ tcBoxDist t s x := by
  change ¬ ∀ i, tcPeakSq (tcPick t s i) (x i) < ε^2 at hx
  push_neg at hx
  obtain ⟨i,hi⟩ := hx
  exact hi.trans (Finset.single_le_sum
    (f := fun j => tcPeakSq (tcPick t s j) (x j))
    (fun _ _ => tcPeakSq_nonneg _ _) (Finset.mem_univ i))

theorem tcPick_sum (a b : ℝ) : ∑ i, tcPick a b i = 2*a + 6*b := by
  rw [Fin.sum_univ_eight]
  simp only [tcPick, if_pos (show (0 : Fin 8).val < 2 by decide),
    if_pos (show (1 : Fin 8).val < 2 by decide),
    if_neg (show ¬ (2 : Fin 8).val < 2 by decide),
    if_neg (show ¬ (3 : Fin 8).val < 2 by decide),
    if_neg (show ¬ (4 : Fin 8).val < 2 by decide),
    if_neg (show ¬ (5 : Fin 8).val < 2 by decide),
    if_neg (show ¬ (6 : Fin 8).val < 2 by decide),
    if_neg (show ¬ (7 : Fin 8).val < 2 by decide)]
  ring

structure TCCurveData (C : Fin 8 → ℝ → ℂ) (A : Layout) (f : ℕ → ℕ)
    (t s ρ R D δ H : ℝ) : Prop where
  path : ∀ i, OneTurn (C i)
  smooth : ∀ i, ContDiffOn ℝ 1 (C i) (Icc 0 1)
  bound : ∀ x ∈ Icc (0:Fin 8 → ℝ) 1, ∀ i, ‖(contourNodes C x i:ℂ)‖ ≤ ρ ∧
    ‖(contourNodes C x i:ℂ)⁻¹‖ ≤ R ∧ ‖logJac (C i) (x i)‖ ≤ D
  quad : ∀ x ∈ Icc (0:Fin 8 → ℝ) 1,
    tcPhaseCost A.first A.second f A.H.length (contourNodes C x) ≤ H - δ * tcBoxDist t s x

variable {x : ℕ → ℝ} {m : ℕ → ℕ} {f : ℕ → ℕ → ℕ} {q L j : ℕ}
  {u v : ℝ} {a b : ℂ} {z w : ℕ → ℂ} {d : ℝ}

def MovingSignData.contours [Palette] (h : MovingSignData x q L j u v m f a b z w d) (i : ℕ) :=
  tcPick (h.left.movingCurve (z i)) (h.right.movingCurve (w i))

theorem MovingSignData.curve_data [Palette] (h : MovingSignData x q L j u v m f a b z w d)
    (hq : 1 ≤ q) (hL : 3 ≤ L) (hj : 2 ≤ j)
    (hm : StrictMono m) (hl : ProfileLimit (stretch Limit.alpha) x m f) :
    ∃ t s ρ R D δ : ℝ, t ∈ Ioo (0:ℝ) 1 ∧ s ∈ Ioo (0:ℝ) 1 ∧ t ≠ 1-t ∧ s ≠ 1-s ∧
      h.left.curve t = a ∧ h.right.curve s = b ∧
      0 < ρ ∧ ρ < 1 ∧ 0 < R ∧ 0 < D ∧ 0 < δ ∧ ∀ᶠ i in atTop,
      TCCurveData (h.contours i) (atLayout q L j (m i)) (f i) t s ρ R D δ
        (leadingCost q L j (m i) (f i) (z i) (w i)) := by
  have hj' : (1:ℝ) < j := Nat.one_lt_cast.mpr hj
  have hγ := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hj')).mpr hj')
  have hp := phase_analytic (r := fun i => (paperRank q L j (m i) : ℝ)) hl hγ
    ((paper_layout_scale q hq L hL j hj).comp hm.tendsto_atTop)
  have hu := paper_phase_limit q hq L hL j hj hm hl
  have hs : ∀ᶠ i in atTop, ∀ y ∈ Metric.ball (0:ℂ) 1,
      movingPhase q L j m f i (conj y) = conj (movingPhase q L j m f i y) :=
    Eventually.of_forall fun _ _ _ => phaseSeries_conj _ _
  obtain ⟨hr,hr'⟩ := paper_layout_ratios q hq L hL j hj
  obtain ⟨t,δ₁,ht,ht',htz,hδ₁,h₁⟩ := h.left.move_quadratic
    (Q := movingFirst q L j m) (G := movingPhase q L j m f) h.leftLim hp.1 hp.2 hu hs
    (hr.comp hm.tendsto_atTop) (h.leftPeak.mono fun _ h' => h'.data.2.2.2)
  obtain ⟨s,δ₂,hs₀,hs',hsw,hδ₂,h₂⟩ := h.right.move_quadratic
    (Q := movingSecond q L j m) (G := movingPhase q L j m f) h.rightLim hp.1 hp.2 hu hs
    (hr'.comp hm.tendsto_atTop) (h.rightPeak.mono fun _ h' => h'.data.2.2.2)
  obtain ⟨ρ₁,R₁,D₁,hρ₁,hρ₁',hR₁,hD₁,hb₁⟩ := h.left.movingCurve_bounds h.leftLim
  obtain ⟨ρ₂,R₂,D₂,hρ₂,hρ₂',hR₂,hD₂,hb₂⟩ := h.right.movingCurve_bounds h.rightLim
  refine ⟨t,s,max ρ₁ ρ₂,max R₁ R₂,max D₁ D₂,min δ₁ δ₂,ht,hs₀,ht',hs',htz,hsw,
    lt_max_of_lt_left hρ₁,max_lt hρ₁' hρ₂',lt_max_of_lt_left hR₁,lt_max_of_lt_left hD₁,
    lt_min hδ₁ hδ₂,?_⟩
  filter_upwards [h₁,h₂,hb₁,hb₂] with i hi hi' hbi hbi'
  constructor
  · intro k
    unfold contours tcPick
    split
    · exact hi.1
    · exact hi'.1
  · intro k
    unfold contours tcPick
    split
    · exact hi.2.1
    · exact hi'.2.1
  · intro y hy k
    have hk : y k ∈ Icc (0:ℝ) 1 := ⟨hy.1 k,hy.2 k⟩
    by_cases hlt : k.val < 2
    · simp only [contourNodes,contours,tcPick,if_pos hlt,hi.1.unit_eq hk]
      obtain ⟨ha,hb,hc⟩ := hbi (y k) hk
      exact ⟨ha.trans (le_max_left _ _),hb.trans (le_max_left _ _),hc.trans (le_max_left _ _)⟩
    · simp only [contourNodes,contours,tcPick,if_neg hlt,hi'.1.unit_eq hk]
      obtain ⟨ha,hb,hc⟩ := hbi' (y k) hk
      exact ⟨ha.trans (le_max_right _ _),hb.trans (le_max_right _ _),hc.trans (le_max_right _ _)⟩
  · intro y hy
    let A := atLayout q L j (m i)
    let p := movingPhase q L j m f i
    let U := cost p (movingFirst q L j m i) (z i)
    let V := cost p (movingSecond q L j m i) (w i)
    change tcPhaseCost A.first A.second (f i) A.H.length (contourNodes (h.contours i) y) ≤
      2*U+6*V-min δ₁ δ₂ * tcBoxDist t s y
    rw [tcPhaseCost,← tcPick_sum,tcBoxDist,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro k _
    have hk : y k ∈ Icc (0:ℝ) 1 := ⟨hy.1 k,hy.2 k⟩
    by_cases hlt : k.val < 2
    · simp only [contourNodes,contours,tcPick,if_pos hlt,hi.1.unit_eq hk]
      exact (hi.2.2.2.2 (y k) hk).trans
        (sub_le_sub_left (mul_le_mul_of_nonneg_right (min_le_left _ _) (tcPeakSq_nonneg _ _)) _)
    · simp only [contourNodes,contours,tcPick,if_neg hlt,hi'.1.unit_eq hk]
      exact (hi'.2.2.2.2 (y k) hk).trans
        (sub_le_sub_left (mul_le_mul_of_nonneg_right (min_le_right _ _) (tcPeakSq_nonneg _ _)) _)

end Hopkins
