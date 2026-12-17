import Valley

/-!
Finite counting identities. The filter P here is arbitrary, so the equivalences
continue to hold inside a prescribed conjugacy class.
-/
namespace Valley
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
variable {n : ℕ}

local instance permType (n : ℕ) : Fintype (Perm n) := Fintype.ofFinite _

abbrev HookPerm (P : Perm n → Prop) (k : ℕ) :=
  {σ : Perm n // Initial σ k ∧ P σ}

abbrev Mask (P : Perm n → Prop) (k : ℕ) :=
  {S : Finset (Fin (n+1)) // S.card=k ∧ 0∉S ∧ P (encode S)}

abbrev SignedMask (P : Perm n → Prop) (k : ℕ) :=
  {S : Finset (Fin (n+1)) // S.card=k ∧ P (encode S)}

def hookCount (P : Perm n → Prop) (k : ℕ) := Fintype.card (HookPerm P k)
def maskCount (P : Perm n → Prop) (k : ℕ) := Fintype.card (Mask P k)
def rawCount (P : Perm n → Prop) (k : ℕ) := Fintype.card (SignedMask P k)

theorem not_left {k : ℕ} {σ : Perm n} (h : Initial σ k) : 0 ∉ prefixSet σ k := by
  intro z
  have p := (mem_prefix _ _ _).mp z
  have q := (h.minimum (σ.symm 0)).mp (σ.apply_symm_apply 0)
  omega

def encodeMask (P : Perm n → Prop) (k : ℕ) (S : Mask P k) : HookPerm P k :=
  ⟨encode S, by
    have h := initial_encoded S.val
    rw [erase_eq_of_not_mem S.property.2.1,S.property.1] at h
    exact ⟨h,S.property.2.2⟩⟩

def recoverMask (P : Perm n → Prop) (k : ℕ) (σ : HookPerm P k) : Mask P k :=
  ⟨prefixSet σ k, prefix_card _ _ σ.property.1.1,not_left σ.property.1,by
    rw [σ.property.1.encode_prefix]
    exact σ.property.2⟩

/-- The requested bijection, with an arbitrary filter on permutations. -/
def valleyEquiv (P : Perm n → Prop) (k : ℕ) : Mask P k ≃ HookPerm P k where
  toFun := encodeMask P k
  invFun := recoverMask P k
  left_inv S := by
    apply Subtype.ext
    change prefixSet (encode S.val) k = S.val
    have h := prefix_encode S.val
    rwa [erase_eq_of_not_mem S.property.2.1,S.property.1] at h
  right_inv σ := Subtype.ext σ.property.1.encode_prefix

theorem hook_eq_masks (P : Perm n → Prop) (k : ℕ) :
    hookCount P k = maskCount P k :=
  Fintype.card_congr (valleyEquiv P k).symm

theorem hook_above (P : Perm n → Prop) (k : ℕ) (hk : n<k) :
    hookCount P k=0 := by
  apply Fintype.card_eq_zero_iff.mpr
  exact ⟨fun σ => (not_le.mpr hk) σ.property.1.1⟩

def eraseMin (P : Perm n → Prop) (k : ℕ) (S : SignedMask P (k+1)) :
    Mask P (k+1) ⊕ Mask P k :=
  if p : (0 : Fin (n+1)) ∈ S.val then
    Sum.inr ⟨S.val.erase 0, by rw [card_erase_of_mem p,S.property.1,Nat.add_sub_cancel],
      not_mem_erase _ _,by rw [erase_encode];exact S.property.2⟩
  else Sum.inl ⟨S.val,S.property.1,p,S.property.2⟩

def addMin (P : Perm n → Prop) (k : ℕ) :
    Mask P (k+1) ⊕ Mask P k → SignedMask P (k+1)
  | Sum.inl S => ⟨S.val,S.property.1,S.property.2.2⟩
  | Sum.inr S => ⟨insert 0 S.val,
      by rw [card_insert_of_not_mem S.property.2.1,S.property.1],
      by rw [←erase_encode,erase_insert S.property.2.1];exact S.property.2.2⟩

def splitEquiv (P : Perm n → Prop) (k : ℕ) :
    SignedMask P (k+1) ≃ Mask P (k+1) ⊕ Mask P k where
  toFun := eraseMin P k
  invFun := addMin P k
  left_inv S := by
    unfold eraseMin
    split
    · rename_i p
      exact Subtype.ext (insert_erase p)
    exact Subtype.ext rfl
  right_inv T := by
    cases T with
    | inl S =>
      simp only [addMin,eraseMin,dif_neg S.property.2.1]
    | inr S =>
      simp only [addMin,eraseMin,dif_pos (mem_insert_self _ _)]
      congr 1
      exact Subtype.ext (erase_insert S.property.2.1)

def zeroEquiv (P : Perm n → Prop) : SignedMask P 0 ≃ Mask P 0 where
  toFun S := ⟨S.val,S.property.1,by rw [card_eq_zero.mp S.property.1];simp,S.property.2⟩
  invFun S := ⟨S.val,S.property.1,S.property.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem raw_zero (P : Perm n → Prop) : rawCount P 0 = hookCount P 0 := by
  rw [hook_eq_masks]
  exact Fintype.card_congr (zeroEquiv P)

theorem raw_succ (P : Perm n → Prop) (k : ℕ) :
    rawCount P (k+1) = hookCount P (k+1) + hookCount P k := by
  rw [hook_eq_masks,hook_eq_masks]
  unfold rawCount maskCount
  rw [Fintype.card_congr (splitEquiv P k),Fintype.card_sum]

/-- Because the sign of the entry 1 may be chosen either way, each raw
coefficient is precisely the sum of two successive hook coefficients. -/
theorem hook_unique (P : Perm n → Prop) (a : ℕ → ℤ)
    (z : a 0 = rawCount P 0)
    (rec : ∀ k, a (k+1)+a k = rawCount P (k+1)) :
    ∀ k, a k = hookCount P k := by
  intro k
  induction k with
  | zero => rw [z,raw_zero]
  | succ k ih =>
    have u := rec k
    rw [ih,raw_succ,Nat.cast_add] at u
    exact add_right_cancel u

#print axioms valleyEquiv
#print axioms hook_eq_masks
#print axioms splitEquiv
#print axioms raw_zero
#print axioms raw_succ
#print axioms hook_unique
end
end Valley
