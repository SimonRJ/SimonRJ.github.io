import Hopkins.TailSchurBalance

/-!
# Balanced residual for actual profiles and arbitrary cluster order

The residual consists of the averaged offset monomial times the
Vandermonde and the exponential of the mixed power-sum coupling.
Permutations may change with the column. The rank here excludes the
eight tail rows.
-/
noncomputable section
namespace Hopkins
open Finset Filter Topology
open scoped ComplexConjugate

def clusterResidual (L : ℕ) (f : ℕ → ℕ) (r : ℝ) (w : Fin 8 → ℂˣ) : ℂ :=
  tailAverage 0 0 L w * Complex.exp (columnCoupling f r (fun i => (w i:ℂ)))

theorem clusterPerm_compose (π σ : ClusterPerm) :
    clusterPerm π ∘ clusterPerm σ = ⇑(clusterPerm (π * σ)) := by
  funext i
  refine Fin.addCases (m:=2) (n:=6) (fun j => ?_) (fun j => ?_) i <;>
    simp only [Function.comp_apply,clusterPerm_left,clusterPerm_right] <;> rfl

theorem tailAverage_permute (t₁ t₂ L : ℕ) (w : Fin 8 → ℂˣ) (π : ClusterPerm) :
    tailAverage t₁ t₂ L (w ∘ clusterPerm π) = tailAverage t₁ t₂ L w := by
  unfold tailAverage
  simp only [Function.comp_assoc,clusterPerm_compose]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft π) (fun σ =>
    targetProduct (tail t₁ t₂ L) (w ∘ clusterPerm σ) * weylProduct (w ∘ clusterPerm σ))

theorem coupling_permute (A : ℕ → ℝ) (w : Fin 8 → ℂ) (π : Equiv.Perm (Fin 8)) :
    coupling A (w ∘ π) = coupling A w := by
  unfold coupling
  refine tsum_congr fun k => ?_
  have h : ∑ i, (w ∘ π) i ^ k = ∑ i, w i ^ k := Equiv.sum_comp π (fun i => w i ^ k)
  rw [couplingKernel,couplingKernel,h]

theorem clusterResidual_permute (L : ℕ) (f : ℕ → ℕ) (r : ℝ)
    (w : Fin 8 → ℂˣ) (π : ClusterPerm) :
    clusterResidual L f r (w ∘ clusterPerm π) = clusterResidual L f r w := by
  unfold clusterResidual columnCoupling
  rw [tailAverage_permute]
  exact congrArg (fun z => tailAverage 0 0 L w * Complex.exp z)
    (coupling_permute _ (fun i => (w i:ℂ)) (clusterPerm π))

theorem grouped_tail_disk {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) (j : Fin 8) :
    ‖Fin.append (pairNodes z) (groupedSix w) j‖ < 1 := by
  refine Fin.addCases (m:=2) (n:=6) (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left]
    fin_cases i <;> simp [pairNodes,hz]
  · rw [Fin.append_right]
    refine Fin.addCases (m:=3) (n:=3) (fun k => ?_) (fun k => ?_) i <;>
      simp only [groupedSix,Fin.append_left,Fin.append_right,Complex.norm_conj,hw]

theorem balanced_column_limit [Palette] (q : ℕ) (hq : 1 ≤ q) (L : ℕ) (hL : 3 ≤ L)
    (j : ℕ) (hj : 2 ≤ j) {m : ℕ → ℕ} {X : ℕ → ℝ} {f : ℕ → ℕ → ℕ}
    (hm : StrictMono m) (hf : ProfileLimit (stretch OPAC038.Limit.alpha) X m f)
    {z w α β : ℂ} {x y : Fin 3 → ℝ} {a : ℕ → Fin 2 → ℂˣ} {u v : ℕ → Fin 3 → ℂˣ}
    (hz : z ≠ 0) (hw : w ≠ 0) (hdz : ‖z‖ < 1) (hdw : ‖w‖ < 1)
    (ha : ∀ i, Tendsto (fun n => (a n i:ℂ)) atTop (𝓝 (pairNodes z i)))
    (hu : ∀ i, Tendsto (fun n => (u n i:ℂ)) atTop (𝓝 w))
    (hv : ∀ i, Tendsto (fun n => (v n i:ℂ)) atTop (𝓝 (conj w)))
    (hd : scaledLocalDiff atTop (fun n => Real.sqrt (paperRank q L j (m n) : ℝ)) u w α x)
    (he : scaledLocalDiff atTop (fun n => Real.sqrt (paperRank q L j (m n) : ℝ)) v (conj w) β y)
    (π : ℕ → ClusterPerm) :
    Tendsto (fun n => (1440:ℂ) * (paperRank q L j (m n):ℂ)^6 *
      clusterResidual L (f n) (paperRank q L j (m n))
        (groupedTail (a n) (u n) (v n) ∘ clusterPerm (π n))) atTop
      (𝓝 (saddleTailFactor (limitCouplingCoeff X (1-1/(j:ℝ))) L z w *
        localCube α x * localCube β y)) := by
  have hB := paper_coupling_limit q hq L hL j hj hm hf
    (w := fun n i => (groupedTail (a n) (u n) (v n) i:ℂ))
    (grouped_tail_limit ha hu hv) (grouped_tail_disk hdz hdw)
  unfold limitCoupling at hB
  rw [grouped_coupling] at hB
  have hp (r : ℕ) : (Real.sqrt (r:ℝ):ℂ)^12 = (r:ℂ)^6 := by
    rw [show 12 = 2 * 6 by decide,pow_mul,← Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg _),
      Complex.ofReal_natCast]
  refine (balanced_residual_limit hz hw ha hu hv hd he hB L).congr'
    (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [clusterResidual_permute,clusterResidual,hp,mul_assoc _ _ (Complex.exp _)]

end Hopkins
