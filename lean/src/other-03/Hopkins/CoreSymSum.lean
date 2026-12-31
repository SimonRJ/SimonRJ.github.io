import Hopkins.CoreSymFactors

/-!
# Exact symmetrisation of a core of arbitrary finite block sizes

The alternant identity is polynomial after clearing the powers of the
units. No distinctness assumption is made on nodes within or between
blocks. The factorial is introduced only when the sum becomes an average.
-/
noncomputable section
namespace Hopkins
open Finset Matrix

variable {n : ℕ} {B : Type*} [LinearOrder B] (h : Fin n → B) (z : Fin n → ℂˣ)

theorem weyl_sum_all :
    (∑ σ : Equiv.Perm (Fin n), weylProduct (z ∘ σ)) =
    weylProduct z * weylProduct (invertedNodes z) := by
  rw [weyl_double,Matrix.det_apply' (vandermonde (fun i => (z i:ℂ))),mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [weyl_permute]
  simp only [vandermonde_apply]
  ring

def coreSquared :=
  ∏ j, ∏ i, if h i = h j ∧ i < j then
    (1 - (z j:ℂ) / z i) * (1 - (z i:ℂ) / z j) else 1

theorem coreSquared_eq :
    coreSquared h z = coreWithin h z * coreWithin h (invertedNodes z) := by
  rw [coreSquared,coreWithin,coreWithin,← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  split <;> simp only [invertedNodes,Units.val_inv_eq_inv_val,inv_div_inv,mul_one]

theorem coreBlockNodes_inverted (b : B) :
    coreBlockNodes h (invertedNodes z) b = invertedNodes (coreBlockNodes h z b) := rfl

variable [Fintype B]

theorem coreSquared_blocks :
    coreSquared h z = ∏ b, weylProduct (coreBlockNodes h z b) *
      weylProduct (invertedNodes (coreBlockNodes h z b)) := by
  rw [coreSquared_eq,coreWithin_blocks,coreWithin_blocks,← prod_mul_distrib]
  simp only [coreBlockNodes_inverted]

theorem corePermSet_weyl_sum (hh : Antitone h) :
    (∑ π ∈ corePermSet h, weylProduct (z ∘ π)) = coreCross h z * coreSquared h z := by
  rw [corePermSet_sum,coreSquared_blocks]
  simp only [weyl_permute_blocks h z hh,← mul_sum]
  congr 1
  rw [← Fintype.prod_sum (fun b (σ : Equiv.Perm (Fin (coreBlockSize h b))) =>
    weylProduct (coreBlockNodes h z b ∘ σ))]
  simp only [weyl_sum_all]

def normalizedCoreBlock {m : ℕ} (w : Fin m → ℂˣ) :=
  (m.factorial : ℂ)⁻¹ * (weylProduct w * weylProduct (invertedNodes w))

theorem corePermSet_weyl_average (hh : Antitone h) :
    ((corePermSet h).card:ℂ)⁻¹ * (∑ π ∈ corePermSet h, weylProduct (z ∘ π)) =
      coreCross h z * ∏ b, normalizedCoreBlock (coreBlockNodes h z b) := by
  rw [corePermSet_weyl_sum h z hh,corePermSet_card,coreSquared_blocks,mul_left_comm,
    Nat.cast_prod,← prod_inv_distrib,← prod_mul_distrib]
  rfl

end Hopkins
