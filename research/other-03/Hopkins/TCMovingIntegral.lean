import Hopkins.TCMovingContour

/-!
# Localisation for the ideal two-cluster integral

The affine contours give exact Laurent moments and an integrable ideal
integrand. Outside any fixed collection of saddle windows the absolute
integral is little-o of the full positive saddle scale.
-/

noncomputable section
namespace Hopkins
open Filter Topology Set MeasureTheory OPAC038 OPAC038.Singletons

variable {t s ρ R D δ F ε : ℝ} {q L j : ℕ}

theorem TCCurveData.off_bound [Palette] {C : Fin 8 → ℝ → ℂ} {n : ℕ}
    {f : ℕ → ℕ} {z w : ℂ}
    (h : TCCurveData C (atLayout q L j n) f t s ρ R D δ (leadingCost q L j n f z w))
    (hL : 3 ≤ L) (hr : 0 < paperRank q L j n)
    (hf : ∀ k, (f k:ℝ) / (paperRank q L j n : ℝ)^2 ≤ F)
    (hρ : ρ < 1) (hR : 0 < R) (hδ : 0 < δ) (ε : ℝ) :
    (∫ y in (tcBox t s ε)ᶜ, ‖contourJacobian C y *
      tcIdeal (atLayout q L j n) L f (contourNodes C y)‖ ∂cubeMeasure 7) ≤
      tcGapRatio (D^8 * tcPhaseConstant L ρ R F) (δ*ε^2) (paperRank q L j n) *
        leadingScale q L j n f z w := by
  let A := atLayout q L j n
  let S := (tcBox t s ε)ᶜ ∩ Icc (0:Fin 8 → ℝ) 1
  have he : (tcBox t s ε)ᶜ =ᵐ[cubeMeasure 7] S := by
    filter_upwards [tc_cube_ae] with y hy
    exact propext ⟨fun h' => ⟨h',hy⟩,fun h' => h'.1⟩
  have hj (y : Fin 8 → ℝ) (hy : y ∈ S) : ‖contourJacobian C y‖ ≤ D^8 := by
    rw [contourJacobian,norm_prod]
    apply (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun k _ =>
      (h.bound y hy.2 k).2.2)).trans_eq
    rw [Finset.prod_const,Finset.card_fin]
  have hg (y : Fin 8 → ℝ) (hy : y ∈ S) :
      tcPhaseCost A.first A.second f A.H.length (contourNodes C y) ≤
      leadingCost q L j n f z w - δ*ε^2 :=
    (h.quad y hy.2).trans (sub_le_sub_left
      (mul_le_mul_of_nonneg_left (tcBox_dist hy.1) hδ.le) _)
  have hb := tc_off_gap_integral (μ := cubeMeasure 7) (S := S) (W := contourNodes C)
    (J := contourJacobian C) A.first A.second hL (Nat.cast_pos.mpr hr)
    (paperTailDegree q L j n) hf hρ hR (by positivity : 0 ≤ D^8)
    (fun y hy k => (h.bound y hy.2 k).1) (fun y hy k => (h.bound y hy.2 k).2.1) hj hg
  rw [setIntegral_congr_set he]
  have eq (y : Fin 8 → ℝ) : ‖contourJacobian C y * tcIdeal A L f (contourNodes C y)‖ =
      (A.H.length:ℝ)^tailDegree A.first A.second L *
      ‖contourJacobian C y *
        (tailAverage A.first A.second L (contourNodes C y) * tcMain f A.H.length (contourNodes C y))‖ := by
    rw [tcIdeal,mul_left_comm,norm_mul,norm_pow,Complex.norm_natCast]
  change (∫ y in S, ‖contourJacobian C y * tcIdeal A L f (contourNodes C y)‖
      ∂cubeMeasure 7) ≤ _
  simp_rw [eq]
  rw [integral_const_mul]
  exact hb

variable {x : ℕ → ℝ} {m : ℕ → ℕ} {f : ℕ → ℕ → ℕ}
  {u v : ℝ} {a b : ℂ} {z w : ℕ → ℂ} {d : ℝ}

namespace MovingSignData

variable [Palette]
variable (h : MovingSignData x q L j u v m f a b z w d)

def integrand (i : ℕ) (y : Fin 8 → ℝ) : ℂ :=
  contourJacobian (h.contours i) y *
    tcIdeal (atLayout q L j (m i)) L (f i) (contourNodes (h.contours i) y)

def scale (_h : MovingSignData x q L j u v m f a b z w d) (i : ℕ) : ℝ := leadingScale q L j (m i) (f i) (z i) (w i)

def RegularContours (t s ρ R D δ : ℝ) : Prop :=
  ∀ᶠ i in atTop, TCCurveData (h.contours i) (atLayout q L j (m i)) (f i) t s ρ R D δ
    (leadingCost q L j (m i) (f i) (z i) (w i))

theorem regular_integrals (hq : 1 ≤ q) (hL : 3 ≤ L) (hj : 2 ≤ j) (hm : StrictMono m)
    (hf : ∀ i, f i ∈ columns (m i)) (hc : h.RegularContours t s ρ R D δ) :
    ∀ᶠ i in atTop,
      MonomialMoments (cubeMeasure 7) (contourNodes (h.contours i)) (contourJacobian (h.contours i)) ∧
      (∀ᵐ y ∂cubeMeasure 7, ∀ k, ‖(contourNodes (h.contours i) y k:ℂ)‖ ≤ ρ) ∧
      Integrable (h.integrand i) (cubeMeasure 7) := by
  have hr := (paper_layout_rank_grows q hq L hL j hj).comp hm.tendsto_atTop
  filter_upwards [hc,hr.eventually (eventually_gt_atTop 0)] with i hi hri
  exact ⟨contour_moments hi.path hi.smooth,
    tc_cube_ae.mono (fun y hy k => (hi.bound y hy k).1),
    tcIdeal_contour_integrable hi.path hi.smooth _ L hri ((mem_columns _ _).mp (hf i)).2.1⟩

theorem off_limit (hq : 1 ≤ q) (hL : 3 ≤ L) (hj : 2 ≤ j) (hm : StrictMono m)
    (hf : ∀ i, f i ∈ columns (m i)) (hl : ProfileLimit (stretch Limit.alpha) x m f)
    (hc : h.RegularContours t s ρ R D δ) (hρ : ρ < 1) (hR : 0 < R)
    (hδ : 0 < δ) (hε : 0 < ε) :
    Tendsto (fun i => (∫ y in (tcBox t s ε)ᶜ, ‖h.integrand i y‖ ∂cubeMeasure 7) /
      h.scale i) atTop (𝓝 0) := by
  obtain ⟨F,hF,hcap⟩ := tc_column_cap hq hL hj hm hl
  have hr := (paper_layout_rank_grows q hq L hL j hj).comp hm.tendsto_atTop
  have hr' := hr.eventually (eventually_gt_atTop 0)
  have hlim := (tc_gap_rank_limit (D^8 * tcPhaseConstant L ρ R F)
    (mul_pos hδ (pow_pos hε 2)) q hq L hL j hj).comp hm.tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [hr'] with i hri
    exact div_nonneg (integral_nonneg (fun _ => norm_nonneg _)) (leadingScale_pos hri _ _ _).le
  filter_upwards [hr',hc,hcap] with i hri hi hFi
  rw [div_le_iff₀ (show 0 < h.scale i from leadingScale_pos hri _ _ _)]
  apply hi.off_bound hL hri _ hρ hR hδ ε
  intro k
  by_cases hk : k = 0
  · rw [hk,((mem_columns _ _).mp (hf i)).1,Nat.cast_zero,zero_div]
    exact hF
  exact (div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hri) 2)).mpr (hFi k (Nat.pos_of_ne_zero hk))

end MovingSignData
end Hopkins
