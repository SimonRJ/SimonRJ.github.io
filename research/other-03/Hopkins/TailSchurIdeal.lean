import Hopkins.TailSchurColumn
import Hopkins.TCTail
import Hopkins.RealPhase

/-! Exact separation of the one-variable exponentials in the reference integral. -/
noncomputable section
namespace Hopkins
open Finset
open scoped ComplexConjugate

def clusterTerm (t : ℕ) (g : ℂ → ℂ) (r : ℝ) (w : ℂˣ) : ℂ :=
  ((w:ℂ)^t)⁻¹ * Complex.exp ((r:ℂ)*g w)

theorem tcIdeal_decompose (A : Layout) (L : ℕ) (hL : 3 ≤ L) (f : ℕ → ℕ) (w : Fin 8 → ℂˣ) :
    tcIdeal A L f w =
    (A.H.length:ℂ)^tailDegree A.first A.second L *
    (∏ i, clusterTerm (if i.val < 2 then A.first else A.second)
      (columnPhase f A.H.length) A.H.length (w i)) * clusterResidual L f A.H.length w := by
  rw [tcIdeal,tailAverage_decompose _ _ _ hL,tcMain,tcPrincipal,Complex.exp_add,
    Complex.exp_sum,clusterResidual]
  simp only [clusterTerm,prod_mul_distrib]
  ring

theorem tcIdeal_permute (A : Layout) (L : ℕ) (hL : 3 ≤ L) (f : ℕ → ℕ)
    (w : Fin 8 → ℂˣ) (π : ClusterPerm) :
    tcIdeal A L f (w ∘ clusterPerm π) = tcIdeal A L f w := by
  rw [tcIdeal_decompose _ _ hL,tcIdeal_decompose _ _ hL,clusterResidual_permute]
  have h := Equiv.prod_comp (clusterPerm π) (fun i : Fin 8 =>
    clusterTerm (if i.val < 2 then A.first else A.second) (columnPhase f A.H.length)
      A.H.length (w i))
  simp only [clusterPerm_slot] at h
  simp only [Function.comp_apply,h]

theorem clusterTerm_conj (t : ℕ) (f : ℕ → ℕ) (r : ℝ) {z w : ℂˣ} (h : (w:ℂ) = conj (z:ℂ)) :
    clusterTerm t (columnPhase f r) r w = conj (clusterTerm t (columnPhase f r) r z) := by
  simp only [clusterTerm,columnPhase,h,phaseSeries_conj,map_mul,map_inv₀,map_pow,
    Complex.conj_ofReal,← Complex.exp_conj]

theorem clusterTerm_norm (t : ℕ) (g : ℂ → ℂ) {r : ℝ} (hr : 0 < r) (z : ℂˣ) :
    ‖clusterTerm t g r z‖ = Real.exp (r * cost g ((t:ℝ)/r) z) := by
  have hz := norm_pos_iff.mpr z.ne_zero
  have he : r*cost g ((t:ℝ)/r) z = -((t:ℝ)*Real.log ‖(z:ℂ)‖) + r*(g z).re := by
    rw [cost,mul_sub,← mul_assoc,mul_div_cancel₀ _ hr.ne']
    ring
  rw [he,Real.exp_add,Real.exp_neg,Real.exp_nat_mul,Real.exp_log hz,clusterTerm,norm_mul,
    norm_inv,norm_pow,Complex.norm_exp,Complex.re_ofReal_mul]

theorem clusterTerm_pair (t : ℕ) (f : ℕ → ℕ) {r : ℝ} (hr : 0 < r) {z w : ℂˣ}
    (h : (w:ℂ) = conj (z:ℂ)) :
    clusterTerm t (columnPhase f r) r z * clusterTerm t (columnPhase f r) r w =
      (Real.exp (2*r*cost (columnPhase f r) ((t:ℝ)/r) z):ℂ) := by
  rw [clusterTerm_conj _ _ _ h,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    clusterTerm_norm _ _ hr,mul_assoc,two_mul,Real.exp_add,pow_two]

end Hopkins
