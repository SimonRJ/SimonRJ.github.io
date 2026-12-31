import Hopkins.TailSchurLimit

/-!
# The regular factors between groups of colliding nodes

We take the three upper nodes before the three lower nodes. This order
is equivalent to the alternating convention used for the coupling.
-/
noncomputable section
namespace Hopkins
open Finset Filter Topology PowerSeries
open scoped ComplexConjugate

variable {d e : ℕ} {ι : Type*} {l : Filter ι}

def doubleWeyl (w : Fin d → ℂˣ) := weylProduct w * weylProduct (invertedNodes w)

def pairCross (u : Fin d → ℂˣ) (v : Fin e → ℂˣ) :=
  ∏ i, ∏ j, weylPair (u i) (v j)

theorem doubleWeyl_append (u : Fin d → ℂˣ) (v : Fin e → ℂˣ) :
    doubleWeyl (Fin.append u v) = doubleWeyl u * doubleWeyl v * pairCross u v := by
  have he : invertedNodes (Fin.append u v) = Fin.append (invertedNodes u) (invertedNodes v) := by
    funext i
    refine Fin.addCases (m:=d) (n:=e) (fun j => ?_) (fun j => ?_) i
    · simp [invertedNodes,Fin.append_left]
    · simp [invertedNodes,Fin.append_right]
  have hc : pairCross u v = crossProduct u v * crossProduct (invertedNodes u) (invertedNodes v) := by
    rw [pairCross,Finset.prod_comm,crossProduct,crossProduct,← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    simp only [weylPair,invertedNodes,Units.val_inv_eq_inv_val,inv_div_inv]
  rw [doubleWeyl,doubleWeyl,doubleWeyl,he,weylProduct_append,weylProduct_append,hc]
  ring

theorem pairCross_limit {u : ι → Fin d → ℂˣ} {v : ι → Fin e → ℂˣ} {z : ℂ} (hz : z ≠ 0)
    (hu : ∀ i, Tendsto (fun n => (u n i:ℂ)) l (𝓝 z))
    (hv : ∀ j, Tendsto (fun n => (v n j:ℂ)) l (𝓝 (conj z))) :
    Tendsto (fun n => pairCross (u n) (v n)) l (𝓝 (oppositeSaddles z ^ (e*d))) := by
  have hz' : conj z ≠ 0 := (map_ne_zero _).mpr hz
  have h : oppositeSaddles z ^ (e*d) = ∏ _i : Fin d, ∏ _j : Fin e, oppositeSaddles z := by simp [pow_mul]
  rw [h]
  refine tendsto_finset_prod _ fun i _ => tendsto_finset_prod _ fun j _ => ?_
  exact (tendsto_const_nhds.sub ((hv j).div (hu i) hz)).mul
    (tendsto_const_nhds.sub ((hu i).div (hv j) hz'))

def groupedSix (z : ℂ) : Fin 6 → ℂ :=
  Fin.append (fun _ : Fin 3 => z) (fun _ : Fin 3 => conj z)

theorem groupedSix_power_sum (w : ℂ) (k : ℕ) :
    (∑ i, groupedSix w i ^ k) = 3*(w^k + conj w ^ k) := by
  rw [Fin.sum_univ_add (a:=3) (b:=3)]
  simp only [groupedSix,Fin.append_left,Fin.append_right]
  simp
  ring

theorem grouped_coupling (A : ℕ → ℝ) (z w : ℂ) :
    coupling A (Fin.append (pairNodes z) (groupedSix w)) = coupling A (balancedNodes z w) := by
  unfold coupling
  refine tsum_congr fun k => ?_
  rw [couplingKernel,couplingKernel,balanced_power_sum,Fin.sum_univ_add (a:=2) (b:=6)]
  simp only [Fin.append_left, Fin.append_right,groupedSix_power_sum]
  simp [pairNodes,Fin.sum_univ_succ]

theorem grouped_cross (z w : ℂ) :
    clusterCross (pairNodes z) (groupedSix w) = clusterCross (pairNodes z) (triplePairNodes w) := by
  unfold clusterCross
  refine prod_congr rfl fun i _ => ?_
  have he : groupedSix w = ![w,w,w,conj w,conj w,conj w] := by
    funext j
    fin_cases j <;> rfl
  rw [he]
  simp only [triplePairNodes,Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.prod_univ_zero]
  ring

private theorem tail_geo_pair (a b : ℂ) (n : ℕ) :
    coeff ℂ n (tailGeo a * tailGeo b) = twoCoeff a b n := by
  simp only [twoCoeff,cauchyCoeff,coeff_mul,tailGeo,coeff_mk]

theorem schur_pair_value (z : ℂ) (n : ℕ) :
    oneRowSchur (fun i => (pairNodes z i)⁻¹) n = twoCoeff z⁻¹ (conj z)⁻¹ n := by
  simpa [oneRowSchur,pairNodes, Fin.prod_univ_succ] using tail_geo_pair z⁻¹ (conj z)⁻¹ n

theorem schur_grouped_value (z : ℂ) (n : ℕ) :
    oneRowSchur (fun i => (groupedSix z i)⁻¹) n = sixCoeff z⁻¹ (conj z)⁻¹ n := by
  let B := tailGeo z⁻¹ * tailGeo (conj z)⁻¹
  have he : (∏ i, tailGeo (groupedSix z i)⁻¹) = B * (B * B) := by
    rw [Fin.prod_univ_add (a:=3) (b:=3)]
    simp only [groupedSix,Fin.append_left,Fin.append_right,B]
    simp
    ring
  have h (m : ℕ) : coeff ℂ m B = twoCoeff z⁻¹ (conj z)⁻¹ m := tail_geo_pair _ _ _
  rw [oneRowSchur,he,coeff_mul,sixCoeff,cauchyCoeff]
  refine sum_congr rfl fun p _ => ?_
  rw [h,coeff_mul,cauchyCoeff]
  simp only [h]

theorem groupedSix_ne {w : ℂ} (h : w ≠ 0) (i : Fin 6) : groupedSix w i ≠ 0 := by
  refine Fin.addCases (m:=3) (n:=3) (fun j => ?_) (fun j => ?_) i
  · simpa only [groupedSix,Fin.append_left] using h
  · simpa only [groupedSix,Fin.append_right] using ((map_ne_zero (starRingEnd ℂ)).mpr h)

theorem groupedSix_tendsto {u v : ι → Fin 3 → ℂˣ} {w : ℂ}
    (hu : ∀ i, Tendsto (fun n => (u n i:ℂ)) l (𝓝 w))
    (hv : ∀ i, Tendsto (fun n => (v n i:ℂ)) l (𝓝 (conj w))) (i : Fin 6) :
    Tendsto (fun n => ((Fin.append (m:=3) (n:=3) (u n) (v n) i : ℂˣ):ℂ)) l (𝓝 (groupedSix w i)) := by
  refine Fin.addCases (m:=3) (n:=3) (fun j => ?_) (fun j => ?_) i
  · simpa only [groupedSix,Fin.append_left] using hu j
  · simpa only [groupedSix,Fin.append_right] using hv j

end Hopkins
