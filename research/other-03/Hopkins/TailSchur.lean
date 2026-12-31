import Hopkins.TailSchurWeyl

/-!
# Exact Schur factorisation of the two averaged clusters

This is an identity of the actual integrands, valid also at collisions of
nodes. Only divisions by nonzero nodes and the fixed averaging constants
enter the expression. Each one-row Schur factor is evaluated at inverse
nodes and has no choice of branch.
-/
noncomputable section
namespace Hopkins
open Finset OPAC038
variable {d : ℕ}

def schurCluster (k : ℕ) (w : Fin d → ℂˣ) : ℂ :=
  weylProduct w * weylProduct (invertedNodes w) * oneRowSchur (fun i => (w i : ℂ)⁻¹) k

private theorem split_cluster_nodes (a : Fin 2 → ℂˣ) (b : Fin 6 → ℂˣ) (σ : ClusterPerm) :
    (Fin.append a b ∘ clusterPerm σ) = Fin.append (a ∘ σ.1) (b ∘ σ.2) := by
  funext i
  refine Fin.addCases (m:=2) (n:=6) (fun j => ?_) (fun j => ?_) i
  · simp only [Function.comp_apply,clusterPerm_left,Fin.append_left]
  · simp only [Function.comp_apply,clusterPerm_right,Fin.append_right]

private theorem target_pair_residual (a : Fin 2 → ℂˣ) (L : ℕ) :
    targetProduct [0+L-1,0] a = ((a 0 : ℂ)⁻¹)^(L-1) := by
  simp [targetProduct, Character.target, Fin.prod_univ_succ,inv_pow]

private theorem target_six_residual (b : Fin 6 → ℂˣ) (L : ℕ) :
    targetProduct [0+L-3,0,0,0,0,0] b = ((b 0 : ℂ)⁻¹)^(L-3) := by
  simp [targetProduct, Character.target, Fin.prod_univ_succ,inv_pow]

private theorem permuted_tail_offsets (a : Fin 2 → ℂˣ) (b : Fin 6 → ℂˣ)
    (L : ℕ) (σ : ClusterPerm) :
    targetProduct (tail 0 0 L) (Fin.append a b ∘ clusterPerm σ) *
       weylProduct (Fin.append a b ∘ clusterPerm σ) =
     crossProduct a b * (((a (σ.1 0) : ℂ)⁻¹^(L-1) * weylProduct (a ∘ σ.1)) *
       ((b (σ.2 0) : ℂ)⁻¹^(L-3) * weylProduct (b ∘ σ.2))) := by
  rw [split_cluster_nodes,show tail 0 0 L = [0+L-1,0]++[0+L-3,0,0,0,0,0] from rfl,
    targetProduct_append _ _ _ _ rfl,weylProduct_append,crossProduct_reindex,
    crossProduct_reindex_tail,target_pair_residual,target_six_residual]
  simp only [Function.comp_apply]
  ring

theorem tailAverage_residual (a : Fin 2 → ℂˣ) (b : Fin 6 → ℂˣ) (L : ℕ) :
    tailAverage 0 0 L (Fin.append a b) =
      (1440:ℂ)⁻¹ * crossProduct a b * schurCluster (L-1) a * schurCluster (L-3) b := by
  simp only [tailAverage,permuted_tail_offsets,← Finset.mul_sum,schurCluster]
  rw [← cluster_one_row,← cluster_one_row, Fintype.sum_prod_type]
  simp only [← Finset.mul_sum,← Finset.sum_mul]
  ring

theorem tailAverage_schur (t₁ t₂ L : ℕ) (hL : 3 ≤ L) (a : Fin 2 → ℂˣ) (b : Fin 6 → ℂˣ) :
    tailAverage t₁ t₂ L (Fin.append a b) =
      (∏ i, ((a i:ℂ)^t₁)⁻¹) * (∏ i, ((b i:ℂ)^t₂)⁻¹) *
      ((1440:ℂ)⁻¹ * crossProduct a b * schurCluster (L-1) a * schurCluster (L-3) b) := by
  rw [tailAverage_decompose _ _ _ hL,tailAverage_residual, Fin.prod_univ_add (a:=2) (b:=6)]
  congr 2

end Hopkins
