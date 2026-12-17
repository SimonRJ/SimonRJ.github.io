import EffectiveCut
import FinalCut
import SmallIntensity
import LayersSlot

/-! The finite-domain reduction with separate thresholds for the length
and the multiplicity. All predicates about actual characters and the Fourier
estimates still have to be supplied. No finite test is asserted here. -/
namespace Assemble
open AllBands Through32 Uniform EffectiveCut FinalCut Finset

theorem exactLimit {L : ℕ} (hl : 100 ≤ L) : limit L = fixedLimit L := by
  have t : 1 ≤ 4^L := Nat.one_le_pow _ _ (by decide)
  have u : L ≤ exponent L := by
    have a := Nat.mul_le_mul_left (2000*L^2) t
    unfold exponent
    nlinarith
  have p : exponent L < 2^(exponent L) := Nat.lt_two_pow_self
  exact max_eq_right (u.trans p.le)

/-- Given the central and exterior inequalities, the fixed-length proofs,
the remaining mixed-type bounds and the bounded finite test,
any hypothetical failure leads to a contradiction. -/
theorem reduce (L : ℕ) (hl : 100 ≤ L) (K : ℕ) (m : Rows)
    (center : AllBands.Inputs m)
    (outer : ExteriorInputs m L (fixedLimit L))
    (shorter : ∀ r s, 13 ≤ r → r ≤ 15 → 2 ≤ s → Required m r s)
    (sixteen : ∀ s, 2 ≤ s → Edge16Input m s)
    (fixed : ∀ r s, 17 ≤ r → fixedLimit r ≤ s → Required m r s)
    (Fails : (ℕ → ℕ) → Finset ℕ → Prop)
    (conditions : ∀ n, Conditions (fixedLimit L) K m n (Fails n))
    (locality : ∀ n n' A, (∀ r ∈ A, n r = n' r) → Fails n A → Fails n' A)
    (tests : let N := cutoff (fixedLimit L) K
             ∀ v : Fin N → Fin N, ∀ B ⊆ range N, mass (extend v) B < N → ¬ Fails (extend v) B) :
    ∀ n A, ¬ Fails n A := by
  have h : ∀ n, Rules (fixedLimit L) K m n (Fails n) := by
    intro n
    refine ⟨conditions n, ?_⟩
    intro r hr hs
    apply EffectiveCut.uniform m center L hl _ shorter sixteen fixed r (n r) hr
    · rw [exactLimit hl]
      exact hs.le
    · rw [exactLimit hl]
      exact outer
  exact finiteDomain h locality tests

#print axioms exactLimit
#print axioms reduce
end Assemble
