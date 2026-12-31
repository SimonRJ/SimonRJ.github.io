import Hopkins.TailSchurGroups

/-!
# Leading value of the actual balanced residual kernel

The two groups of three have three same-saddle pairs each. The scaling
variable s below is the square root of the rank. Only the first-order
limits of scaled node differences are assumed. In particular no lower
bound on separation of the evaluation points is needed.
-/
noncomputable section
namespace Hopkins
open Finset Filter Topology
open scoped ComplexConjugate

variable {ι : Type*} {l : Filter ι} {s : ι → ℂ} {z w α β : ℂ}
  {a : ι → Fin 2 → ℂˣ} {u v : ι → Fin 3 → ℂˣ} {x y : Fin 3 → ℝ}

theorem pair_nodes_ne (hz : z ≠ 0) (j : Fin 2) : pairNodes z j ≠ 0 := by
  fin_cases j
  · exact hz
  · exact (map_ne_zero _).mpr hz

theorem schur_pair_limit (hz : z ≠ 0)
    (ha : ∀ i, Tendsto (fun n => (a n i:ℂ)) l (𝓝 (pairNodes z i))) (k : ℕ) :
    Tendsto (fun n => schurCluster k (a n)) l
      (𝓝 (oppositeSaddles z * twoCoeff z⁻¹ (conj z)⁻¹ k)) := by
  have hc := one_row_reciprocal_limit ha (pair_nodes_ne hz) k
  rw [schur_pair_value] at hc
  have he (b : Fin 2 → ℂˣ) :
      weylProduct b * weylProduct (invertedNodes b) = weylPair (b 0) (b 1) := by
    rw [weyl_gaussian_product, show gaussianPairs 2 = {(0,1)} from by decide,prod_singleton]
  simp only [schurCluster,he]
  exact ((tendsto_const_nhds.sub ((ha 1).div (ha 0) (pair_nodes_ne hz 0))).mul
    (tendsto_const_nhds.sub ((ha 0).div (ha 1) (pair_nodes_ne hz 1)))).mul hc

def localCube (α : ℂ) (x : Fin 3 → ℝ) := α^6 * (gaussianVandermonde x:ℂ)

def scaledLocalDiff {d : ℕ} (l : Filter ι) (s : ι → ℂ) (u : ι → Fin d → ℂˣ)
    (w α : ℂ) (x : Fin d → ℝ) : Prop :=
  ∀ i j, Tendsto (fun n => s n*((u n i:ℂ)-u n j)) l
      (𝓝 (Complex.I * w * α * ((x i-x j:ℝ):ℂ)))

theorem local_cube_limit (hw : w ≠ 0) (hu : ∀ i, Tendsto (fun n => (u n i:ℂ)) l (𝓝 w))
    (hd : scaledLocalDiff l s u w α x) :
    Tendsto (fun n => s n^6 * doubleWeyl (u n)) l (𝓝 (localCube α x)) := by
  have h := weyl_scaled_limit hu hw hd
  simp only [show (gaussianPairs 3).card = 3 from by decide,← pow_mul] at h
  exact h

theorem schur_grouped_limit (hw : w ≠ 0)
    (hu : ∀ i, Tendsto (fun n => (u n i:ℂ)) l (𝓝 w))
    (hv : ∀ i, Tendsto (fun n => (v n i:ℂ)) l (𝓝 (conj w)))
    (hd : scaledLocalDiff l s u w α x) (he : scaledLocalDiff l s v (conj w) β y) (k : ℕ) :
    Tendsto (fun n => s n^12 * schurCluster k (Fin.append (u n) (v n))) l
      (𝓝 (localCube α x * localCube β y * oppositeSaddles w ^ 9 *
        sixCoeff w⁻¹ (conj w)⁻¹ k)) := by
  have hc := one_row_reciprocal_limit (groupedSix_tendsto hu hv) (groupedSix_ne hw) k
  rw [schur_grouped_value] at hc
  have hlo := local_cube_limit ((map_ne_zero _).mpr hw) hv he
  have hhi := local_cube_limit hw hu hd
  have h := ((hhi.mul hlo).mul (pairCross_limit hw hu hv)).mul hc
  refine h.congr' (Eventually.of_forall fun n => ?_)
  unfold schurCluster
  dsimp only
  rw [← doubleWeyl,doubleWeyl_append]
  ring

def groupedTail (a : Fin 2 → ℂˣ) (u v : Fin 3 → ℂˣ) : Fin 8 → ℂˣ :=
  Fin.append a (Fin.append u v)

theorem grouped_tail_limit
    (ha : ∀ i, Tendsto (fun n => (a n i:ℂ)) l (𝓝 (pairNodes z i)))
    (hu : ∀ i, Tendsto (fun n => (u n i:ℂ)) l (𝓝 w))
    (hv : ∀ i, Tendsto (fun n => (v n i:ℂ)) l (𝓝 (conj w))) (j : Fin 8) :
    Tendsto (fun n => (groupedTail (a n) (u n) (v n) j : ℂ)) l
      (𝓝 (Fin.append (pairNodes z) (groupedSix w) j)) := by
  refine Fin.addCases (m:=2) (n:=6) (fun i => ?_) (fun i => ?_) j
  · simpa only [groupedTail,Fin.append_left] using ha i
  · simpa only [groupedTail,Fin.append_right] using groupedSix_tendsto hu hv i

theorem balanced_residual_limit (hz : z ≠ 0) (hw : w ≠ 0)
    (ha : ∀ i, Tendsto (fun n => (a n i:ℂ)) l (𝓝 (pairNodes z i)))
    (hu : ∀ i, Tendsto (fun n => (u n i:ℂ)) l (𝓝 w))
    (hv : ∀ i, Tendsto (fun n => (v n i:ℂ)) l (𝓝 (conj w)))
    (hd : scaledLocalDiff l s u w α x) (he : scaledLocalDiff l s v (conj w) β y)
    {B : ι → ℂ} {A : ℕ → ℝ} (hB : Tendsto B l (𝓝 (coupling A (balancedNodes z w)))) (L : ℕ) :
    Tendsto (fun n => (1440:ℂ) * s n^12 *
      tailAverage 0 0 L (groupedTail (a n) (u n) (v n)) * Complex.exp (B n)) l
      (𝓝 (saddleTailFactor A L z w * localCube α x * localCube β y)) := by
  have hc := local_cross_limit ha (pair_nodes_ne hz) (groupedSix_tendsto hu hv)
  change Tendsto _ l (𝓝 (clusterCross (pairNodes z) (groupedSix w))) at hc
  rw [grouped_cross] at hc
  have hr := ((hc.mul (schur_pair_limit hz ha (L-1))).mul
    (schur_grouped_limit hw hu hv hd he (L-3))).mul hB.cexp
  have hel : clusterCross (pairNodes z) (triplePairNodes w) *
      (oppositeSaddles z * twoCoeff z⁻¹ (conj z)⁻¹ (L-1)) *
      (localCube α x * localCube β y * oppositeSaddles w ^ 9 *
        sixCoeff w⁻¹ (conj w)⁻¹ (L-3)) * Complex.exp (coupling A (balancedNodes z w)) =
      saddleTailFactor A L z w * localCube α x * localCube β y := by
    unfold saddleTailFactor balancedInteraction
    ring
  rw [hel] at hr
  refine hr.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [groupedTail,tailAverage_residual]
  ring

end Hopkins
