import ValleyCycles

/-!
The combinatorial version of OPAC-016, with no appeal to character identities.
The rows are extended by zero at all unsupported nonnegative indices.
-/
namespace Valley
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

/-- Exact counts inside a cycle type. The ambient size is n+1. -/
def hookRow (n : ℕ) (m : ℕ → ℕ) (k : ℕ) : ℤ :=
  hookCount (fun σ : Perm n => cycles σ=m) k

/-- Equivalent form using positions rather than one-line values. -/
def signedRow (n : ℕ) (m : ℕ → ℕ) (k : ℕ) : ℤ :=
  ((powersetCard k (univ : Finset (Fin (n+1)))).filter
    (fun S => cycles (encode S).symm = m)).card

/-- The all-types conjecture itself. -/
def Problem : Prop := ∀ n m, Partition n m → Band.Unimodal (hookRow n m)

theorem signed_eq_raw (n : ℕ) (m : ℕ → ℕ) (k : ℕ) :
    signedRow n m k = rawCount (fun σ : Perm n => cycles σ=m) k := by
  unfold signedRow rawCount SignedMask
  rw [Fintype.card_subtype]
  congr 2
  ext S
  simp [mem_powersetCard,cycles_inverse]

theorem hook_as_subsets (n : ℕ) (m : ℕ → ℕ) (k : ℕ) :
    hookRow n m k =
    (((powersetCard k ((univ : Finset (Fin (n+1))).erase 0)).filter
      (fun S => cycles (encode S).symm = m)).card:ℤ) := by
  unfold hookRow
  rw [hook_eq_masks]
  unfold maskCount Mask
  rw [Fintype.card_subtype]
  congr 2
  ext S
  simp [mem_powersetCard,subset_erase,cycles_inverse,and_comm,and_left_comm,and_assoc]

theorem hook_bounds (n : ℕ) (m : ℕ → ℕ) (k : ℕ) :
    0 ≤ hookRow n m k ∧ hookRow n m k ≤ (n.choose k:ℤ) := by
  rw [hook_as_subsets]
  constructor
  · exact Int.ofNat_nonneg _
  · apply Int.ofNat_le.mpr
    apply le_trans (card_filter_le _ _)
    rw [card_powersetCard,card_erase_of_mem (mem_univ _),card_fin,Nat.add_sub_cancel]

theorem all_permutations (n k : ℕ) :
    hookCount (fun _ : Perm n => True) k = n.choose k := by
  rw [hook_eq_masks]
  unfold maskCount Mask
  rw [Fintype.card_subtype]
  have e : univ.filter (fun S : Finset (Fin (n+1)) => S.card=k ∧ 0∉S ∧ True) =
      powersetCard k ((univ : Finset (Fin (n+1))).erase 0) := by
    ext S
    simp [mem_powersetCard,subset_erase,and_comm]
  rw [e,card_powersetCard,card_erase_of_mem (mem_univ _),card_fin,Nat.add_sub_cancel]

theorem invalid_zero (n : ℕ) (m : ℕ → ℕ) (h : ¬Partition n m) :
    hookRow n m = fun _ => 0 := by
  funext k
  rw [hook_as_subsets]
  have t (S : Finset (Fin (n+1))) : cycles (encode S).symm ≠ m := by
    intro p
    apply h
    rw [←p]
    exact cycles_partition _
  simp [t]

theorem signed_zero (n : ℕ) (m : ℕ → ℕ) :
    signedRow n m 0 = hookRow n m 0 := by rw [signed_eq_raw,raw_zero];rfl

theorem signed_succ (n : ℕ) (m : ℕ → ℕ) (k : ℕ) :
    signedRow n m (k+1) = hookRow n m (k+1) + hookRow n m k := by
  rw [signed_eq_raw,raw_succ,Nat.cast_add];rfl

theorem coefficient_transfer (n : ℕ) (m : ℕ → ℕ) (a : ℕ → ℤ)
    (z : a 0 = signedRow n m 0)
    (rec : ∀ k, a (k+1)+a k = signedRow n m (k+1)) :
    a = hookRow n m := by
  simp_rw [signed_eq_raw] at z rec
  exact funext (hook_unique (fun σ : Perm n => cycles σ=m) a z rec)

theorem problem_iff : Problem ↔
    ∀ n m, Partition n m → ∃ a : ℕ → ℤ, Band.Unimodal a ∧
      a 0 = signedRow n m 0 ∧ (∀ k, a (k+1)+a k = signedRow n m (k+1)) := by
  constructor
  · intro h n m hm
    exact ⟨hookRow n m,h n m hm,(signed_zero n m).symm,fun k => (signed_succ n m k).symm⟩
  intro h n m hm
  obtain ⟨a,turn,z,rec⟩ := h n m hm
  rwa [←coefficient_transfer n m a z rec]

#print axioms signed_eq_raw
#print axioms hook_as_subsets
#print axioms hook_bounds
#print axioms all_permutations
#print axioms invalid_zero
#print axioms signed_zero
#print axioms signed_succ
#print axioms coefficient_transfer
#print axioms problem_iff
end
end Valley
