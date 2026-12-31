import Hopkins.TCBalanced
import Hopkins.TCGaussianLimit

/-! # Coupled pointwise limit and its signed integral in the canonical cell -/
noncomputable section
namespace Hopkins
open Filter Topology Set MeasureTheory OPAC038
open scoped ComplexConjugate

theorem tcEight_limit {A B C D : ℕ → ℝ → ℂ} {a b c d : ℝ → ℂ}
    (hA : ∀ y, Tendsto (fun i => A i y) atTop (𝓝 (a y)))
    (hB : ∀ y, Tendsto (fun i => B i y) atTop (𝓝 (b y)))
    (hC : ∀ y, Tendsto (fun i => C i y) atTop (𝓝 (c y)))
    (hD : ∀ y, Tendsto (fun i => D i y) atTop (𝓝 (d y))) (y : Fin 8 → ℝ) :
    Tendsto (fun i => tcEight (A i) (B i) (C i) (D i) y) atTop
      (𝓝 (tcEight a b c d y)) := by
  simp only [tcEight,Fin.prod_univ_three]
  exact (((hA (y 0)).mul (hB (y 1))).mul
    (((hC (y 2)).mul (hC (y 3))).mul (hC (y 4)))).mul
    (((hD (y 5)).mul (hD (y 6))).mul (hD (y 7)))

variable {x : ℕ → ℝ} {m : ℕ → ℕ} {f : ℕ → ℕ → ℕ} {q L j : ℕ}
  {u v t s : ℝ} {a b : ℂ} {z w : ℕ → ℂ} {d : ℝ}
namespace MovingSignData
variable [Palette]
variable (h : MovingSignData x q L j u v m f a b z w d)

def edgeDensity (t s : ℝ) :=
  let g := limitPhase x (1-1/(j:ℝ))
  let A := tcDensity (saddleBeta g (q+1/(j:ℝ)) a) (unitTangent h.left.curve t)
  let B := tcDensity (saddleBeta g q b) (unitTangent h.right.curve s)
  tcEight A (fun y => conj (A y)) B (fun y => conj (B y))

theorem edge_limit (hq : 1 ≤ q) (hL : 3 ≤ L) (hj : 2 ≤ j)
    (hm : StrictMono m) (hl : ProfileLimit (stretch Limit.alpha) x m f)
    (ht : t ∈ Ioo (0:ℝ) 1) (hs : s ∈ Ioo (0:ℝ) 1)
    (ha : h.left.curve t = a) (hb : h.right.curve s = b) (y : Fin 8 → ℝ) :
    Tendsto (fun i => h.edges t s i y) atTop (𝓝 (h.edgeDensity t s y)) := by
  have hj' : (1:ℝ) < j := Nat.one_lt_cast.mpr hj
  have hγ := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hj')).mpr hj')
  have hp := phase_analytic (r := fun i => (paperRank q L j (m i) : ℝ)) hl hγ
    ((paper_layout_scale q hq L hL j hj).comp hm.tendsto_atTop)
  have hu := paper_phase_limit q hq L hL j hj hm hl
  have hc : ∀ᶠ i in atTop, ∀ y ∈ Metric.ball (0:ℂ) 1,
      movingPhase q L j m f i (conj y) = conj (movingPhase q L j m f i y) :=
    Eventually.of_forall fun _ _ _ => phaseSeries_conj _ _
  obtain ⟨hr,hr'⟩ := paper_layout_ratios q hq L hL j hj
  have hR : Tendsto (fun i => paperRank q L j (m i)) atTop atTop :=
    (paper_layout_rank_grows q hq L hL j hj).comp hm.tendsto_atTop
  have h₁ := h.left.tc_local_pair (k := fun i => (atLayout q L j (m i)).first)
    (G := movingPhase q L j m f) ht ha hp.1 hp.2 hu (fun _ _ => phaseSeries_conj _ _)
    hc hR (hr.comp hm.tendsto_atTop) h.leftLim (h.leftPeak.mono fun _ h' => h'.data.2.2.2)
  have h₂ := h.right.tc_local_pair (k := fun i => (atLayout q L j (m i)).second)
    (G := movingPhase q L j m f) hs hb hp.1 hp.2 hu (fun _ _ => phaseSeries_conj _ _)
    hc hR (hr'.comp hm.tendsto_atTop) h.rightLim (h.rightPeak.mono fun _ h' => h'.data.2.2.2)
  exact tcEight_limit (fun y => (h₁ y).1) (fun y => (h₁ y).2)
    (fun y => (h₂ y).1) (fun y => (h₂ y).2) y

theorem residual_limit (hq : 1 ≤ q) (hL : 3 ≤ L) (hj : 2 ≤ j)
    (hm : StrictMono m) (hl : ProfileLimit (stretch Limit.alpha) x m f)
    (ht : t ∈ Ioo (0:ℝ) 1) (hs : s ∈ Ioo (0:ℝ) 1)
    (ha : h.left.curve t = a) (hb : h.right.curve s = b) (y : Fin 8 → ℝ) :
    Tendsto (fun i => h.residual t s i y) atTop
      (𝓝 (saddleTailFactor (limitCouplingCoeff x (1-1/(j:ℝ))) L a b *
        localCube (unitTangent h.right.curve s) ![y 2,y 3,y 4] *
        localCube (conj (unitTangent h.right.curve s)) ![y 5,y 6,y 7])) := by
  have hh := balanced_peak_limit q hq L hL j hj hm hl h.left h.right ht ha h.leftLim
    hs hb h.rightLim (y 0) (y 1) ![y 2,y 3,y 4] ![y 5,y 6,y 7] (fun _ => 1)
  simp only [clusterResidual_permute] at hh
  exact hh

theorem tc_canonical (hq : 1 ≤ q) (hL : 3 ≤ L) (hj : 2 ≤ j)
    (hm : StrictMono m) (hl : ProfileLimit (stretch Limit.alpha) x m f)
    (ht : t ∈ Ioo (0:ℝ) 1) (hs : s ∈ Ioo (0:ℝ) 1)
    (ha : h.left.curve t = a) (hb : h.right.curve s = b) :
    ∃ g, h.CellLimit t s tcCanonical (tcSpeeds h.left.curve h.right.curve t s) g ∧
      (∫ y, g y) = (d:ℂ)/40 := by
  have hj' : (1:ℝ) < j := Nat.one_lt_cast.mpr hj
  have hγ := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hj')).mpr hj')
  have hg := (phase_analytic (r := fun i => (paperRank q L j (m i) : ℝ)) hl hγ
    ((paper_layout_scale q hq L hL j hj).comp hm.tendsto_atTop)).1
  refine ⟨_,?_,h.tc_limit_integral hg ht hs ha hb⟩
  intro y
  have hh := ((h.edge_limit hq hL hj hm hl ht hs ha hb y).mul
    (h.residual_limit hq hL hj hm hl ht hs ha hb y)).div_const (1440*(twoSixGaussian:ℂ))
  have hr := (paper_layout_rank_grows q hq L hL j hj).comp hm.tendsto_atTop
  have hna : a ≠ 0 := ha ▸ h.left.curve_spec.1.ne_zero (Ioo_subset_Icc_self ht)
  have hnb : b ≠ 0 := hb ▸ h.right.curve_spec.1.ne_zero (Ioo_subset_Icc_self hs)
  refine Tendsto.congr' (f₁ := fun i => h.edges t s i y * h.residual t s i y /
    (1440*(twoSixGaussian:ℂ))) ?_ ?_
  · filter_upwards [hr.eventually (eventually_gt_atTop 0),
      h.leftLim.eventually_ne hna,h.rightLim.eventually_ne hnb] with i hi hi' hi''
    exact (h.rescaled_eq hL i hi hi' hi'' t s y).symm
  · simp only [tcLimitDensity,tcJointDensity]
    simp only [edgeDensity,tcEight] at hh
    convert hh using 3
    ring
end MovingSignData
end Hopkins
