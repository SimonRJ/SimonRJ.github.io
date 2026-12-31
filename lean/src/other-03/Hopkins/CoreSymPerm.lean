import Hopkins.SymCore

/-!
# Independent permutations of the fibres of a finite height function

Order within each fibre is inherited from the original row. There is
no assumption yet on the order of distinct heights. Empty fibres are
allowed and have permutation order one.
-/
noncomputable section
namespace Hopkins
open Finset

variable {n : ℕ} {B : Type*} [LinearOrder B] (h : Fin n → B)

def coreBlockSize (b : B) : ℕ := Fintype.card {i // h i = b}

def coreBlockOrder (b : B) : Fin (coreBlockSize h b) ≃o {i // h i = b} :=
  Fintype.orderIsoFinOfCardEq _ rfl

def coreBlockIndex (b : B) (i : Fin (coreBlockSize h b)) : Fin n :=
  (coreBlockOrder h b i).val

theorem coreBlockIndex_height (b : B) (i : Fin (coreBlockSize h b)) :
    h (coreBlockIndex h b i) = b := (coreBlockOrder h b i).property

theorem coreBlockIndex_lt (b : B) (i j : Fin (coreBlockSize h b)) :
    coreBlockIndex h b i < coreBlockIndex h b j ↔ i < j :=
  (coreBlockOrder h b).lt_iff_lt

theorem coreBlockIndex_injective (b : B) : Function.Injective (coreBlockIndex h b) :=
  fun _ _ e => (coreBlockOrder h b).injective (Subtype.ext e)

def coreBlockEquiv : (Σ b, Fin (coreBlockSize h b)) ≃ Fin n :=
  (Equiv.sigmaCongrRight fun b => (coreBlockOrder h b).toEquiv).trans (Equiv.sigmaFiberEquiv h)

theorem coreBlockEquiv_apply (b : B) (i : Fin (coreBlockSize h b)) :
    coreBlockEquiv h ⟨b,i⟩ = coreBlockIndex h b i := rfl

theorem coreBlock_prod [Fintype B] {M : Type*} [CommMonoid M] (f : Fin n → M) :
    (∏ i, f i) = ∏ b, ∏ i, f (coreBlockIndex h b i) := by
  rw [← Equiv.prod_comp (coreBlockEquiv h) f,Fintype.prod_sigma]
  rfl

abbrev CoreBlockPerms := ∀ b : B, Equiv.Perm (Fin (coreBlockSize h b))

def coreBlockPerm (σ : CoreBlockPerms h) : Equiv.Perm (Fin n) :=
  (coreBlockEquiv h).permCongr (Equiv.Perm.sigmaCongrRight σ)

theorem coreBlockPerm_apply (σ : CoreBlockPerms h) (b : B) (i : Fin (coreBlockSize h b)) :
    coreBlockPerm h σ (coreBlockIndex h b i) = coreBlockIndex h b (σ b i) := by
  rw [← coreBlockEquiv_apply,coreBlockPerm,Equiv.permCongr_apply,Equiv.symm_apply_apply]
  rfl

def corePermSet := univ.filter fun π : Equiv.Perm (Fin n) => ∀ i, h (π i) = h i

theorem mem_corePermSet (π : Equiv.Perm (Fin n)) :
    π ∈ corePermSet h ↔ ∀ i, h (π i) = h i := by simp [corePermSet]

theorem coreBlockPerm_mem (σ : CoreBlockPerms h) : coreBlockPerm h σ ∈ corePermSet h := by
  rw [mem_corePermSet]
  intro i
  obtain ⟨⟨b,j⟩,rfl⟩ := (coreBlockEquiv h).surjective i
  rw [coreBlockEquiv_apply,coreBlockPerm_apply,coreBlockIndex_height h,coreBlockIndex_height h]

theorem coreBlockPerm_injective : Function.Injective (coreBlockPerm h) := by
  intro σ τ he
  funext b
  apply Equiv.ext
  intro j
  apply coreBlockIndex_injective h b
  rw [← coreBlockPerm_apply,← coreBlockPerm_apply,he]

theorem coreBlockPerm_surjective (π : Equiv.Perm (Fin n)) (hp : π ∈ corePermSet h) :
    ∃ σ : CoreBlockPerms h, coreBlockPerm h σ = π := by
  have hπ := (mem_corePermSet h π).mp hp
  let τ := fun b => π.subtypePerm (p := fun i => h i = b) (fun i => by simp only [hπ])
  let σ := fun b => (coreBlockOrder h b).toEquiv.symm.permCongr (τ b)
  refine ⟨σ,Equiv.ext fun i => ?_⟩
  obtain ⟨⟨b,j⟩,rfl⟩ := (coreBlockEquiv h).surjective i
  rw [coreBlockEquiv_apply,coreBlockPerm_apply]
  change ((coreBlockOrder h b).toEquiv
    ((coreBlockOrder h b).toEquiv.symm.permCongr (τ b) j)).val = _
  rw [Equiv.permCongr_apply,Equiv.apply_symm_apply]
  rfl

theorem corePermSet_card [Fintype B] : (corePermSet h).card = ∏ b, (coreBlockSize h b).factorial := by
  have he : (univ : Finset (CoreBlockPerms h)).card = (corePermSet h).card := by
    refine card_bij (fun σ _ => coreBlockPerm h σ) (fun σ _ => coreBlockPerm_mem h σ)
      (fun _ _ _ _ he => coreBlockPerm_injective h he) ?_
    intro π hp
    obtain ⟨σ,e⟩ := coreBlockPerm_surjective h π hp
    exact ⟨σ,mem_univ _,e⟩
  rw [← he,card_univ,Fintype.card_pi]
  simp only [Fintype.card_perm,Fintype.card_fin]

theorem corePermSet_sum [Fintype B] (f : Equiv.Perm (Fin n) → ℂ) :
    (∑ π ∈ corePermSet h, f π) = ∑ σ : CoreBlockPerms h, f (coreBlockPerm h σ) := by
  symm
  refine sum_bij (fun σ _ => coreBlockPerm h σ) (fun σ _ => coreBlockPerm_mem h σ)
    (fun _ _ _ _ he => coreBlockPerm_injective h he) ?_ (fun _ _ => rfl)
  intro π hp
  obtain ⟨σ,e⟩ := coreBlockPerm_surjective h π hp
  exact ⟨σ,mem_univ _,e⟩

end Hopkins
