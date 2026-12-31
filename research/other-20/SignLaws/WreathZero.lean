import SignLaws.IndexTwo
import SignLaws.Alternating

/-!
# Rows of wreath products that vanish almost everywhere

For a finite group `G` and large `n` the wreath product of `G` with the symmetric group has
an irreducible representation whose trace is zero on almost all conjugacy classes. The same
holds for the subgroup on which the product of the signs is one. The group of order two
gives the groups of signed permutations, of the types B and D.
-/
noncomputable section
open Filter Topology Real Finset Equiv
open scoped Classical
namespace SignLaws.Wreath
open OPAC038 OPAC038.SignCharacter Hopkins.Zeros

variable (G : Type) [Group G]

/-- The projection to the symmetric group. -/
def proj (n : ℕ) : Wr G n →* Perm (Fin n) := SemidirectProduct.rightHom

theorem proj_surjective (n : ℕ) : Function.Surjective (proj G n) :=
  SemidirectProduct.rightHom_surjective

instance [Finite G] (n : ℕ) : Finite (Wr G n) :=
  Finite.of_equiv _ SemidirectProduct.equivProd.symm

variable {G}

/-- A representation that is pulled back along a surjection stays irreducible. -/
theorem pull_simple {Γ S V : Type} [Group Γ] [Group S] [AddCommGroup V] [Module ℂ V]
    (f : Γ →* S) (hf : Function.Surjective f) (ρ : Representation ℂ S V)
    (si : IsSimpleModule (MonoidAlgebra ℂ S) ρ.asModule) :
    IsSimpleModule (MonoidAlgebra ℂ Γ) (Representation.asModule (ρ.comp f)) := by
  have h := subspaces_of_simple ρ si
  refine Schur.simple_of_subspaces _ h.1 fun U hU => h.2 U fun s x hx => ?_
  obtain ⟨g,rfl⟩ := hf s
  exact hU g x hx

theorem trace_conj {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ Γ V) (x z : Γ) :
    LinearMap.trace ℂ V (ρ (z*x*z⁻¹)) = LinearMap.trace ℂ V (ρ x) := by
  rw [map_mul,LinearMap.trace_mul_comm,← map_mul,← mul_assoc,inv_mul_cancel,one_mul]

/-- The product of the signs of the entries. -/
def sgn (ψ : G →* ℤˣ) (n : ℕ) : Wr G n →* ℤˣ where
  toFun x := ∏ i, ψ (x.left i)
  map_one' := by simp
  map_mul' x y := by
    rw [SemidirectProduct.mul_left]
    simp only [Pi.mul_apply,map_mul,prod_mul_distrib]
    congr 1
    exact Fintype.prod_equiv (x.right⁻¹) _ _ fun _ => rfl

theorem sgn_surjective (ψ : G →* ℤˣ) (n : ℕ) :
    Function.Surjective ((proj G n).comp (sgn ψ n).ker.subtype) := by
  intro σ
  refine ⟨⟨SemidirectProduct.inr σ,?_⟩,rfl⟩
  rw [MonoidHom.mem_ker]
  change ∏ _i : Fin n, ψ (1:G) = 1
  simp

/-- The classes on which the block of lengths above the cut is absent are few. -/
theorem few_classes [Finite G] {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, ∀ᶠ n in atTop,
      (Nat.card {C : ConjClasses (Wr G n) // ∀ x, ConjClasses.mk x = C →
        avoids (cut n) m (profile x.right)} : ℝ) ≤ ε * Nat.card (ConjClasses (Wr G n)) := by
  letI := Fintype.ofFinite (ConjClasses G)
  obtain ⟨m,h⟩ := Growth.few_families (ConjClasses G) he
  refine ⟨m,h.mono fun n hn => ?_⟩
  have all : Nat.card (ConjClasses (Wr G n)) = (Growth.families (ConjClasses G) n 0 0).card := by
    rw [Nat.card_congr classes,← Fintype.card_coe,← Nat.card_eq_fintype_card]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun F => ?_)
    rw [Growth.mem_families]
    exact ⟨fun h => ⟨h,fun _ i hi => absurd hi (Nat.not_lt_zero i)⟩,fun h => h.1⟩
  have some : Nat.card {C : ConjClasses (Wr G n) // ∀ x, ConjClasses.mk x = C →
      avoids (cut n) m (profile x.right)} ≤ (Growth.families (ConjClasses G) n (cut n) m).card := by
    rw [← Fintype.card_coe,← Nat.card_eq_fintype_card]
    refine Nat.card_le_card_of_injective (fun C => ⟨(classes C.1).1,?_⟩) ?_
    · obtain ⟨C,hC⟩ := C
      obtain ⟨x,rfl⟩ := ConjClasses.exists_rep C
      refine Growth.mem_families.mpr ⟨(classes _).2,fun c i hi => ?_⟩
      have z := hC x rfl i hi
      rw [← count_total x] at z
      exact sum_eq_zero_iff.mp z c (mem_univ c)
    · intro C D e
      exact Subtype.ext (classes.injective (Subtype.ext (Subtype.mk.inj e)))
  rw [all]
  exact (by exact_mod_cast some : (_:ℝ) ≤ _).trans hn

theorem box_vanish {n m : ℕ} (hn : 0 < n) {f : ℕ → ℕ} (hf : Profile n f)
    (h : ¬ avoids (cut n) m f) : Character.value n (box n) f = 0 := by
  unfold avoids at h
  push_neg at h
  obtain ⟨i,_,hi⟩ := h
  exact box_zero hn (by have := cut_ge n; omega) hf (Nat.pos_of_ne_zero hi)

/-- A share of the classes from the few classes where it fails. -/
theorem share_of_few {A : Type} [Finite A] [Nonempty A] {Q : A → Prop} {ε : ℝ}
    (h : (Nat.card {C // ¬ Q C} : ℝ) < ε * Nat.card A) :
    (1-ε) * Nat.card A < Nat.card {C // Q C} := by
  have c : (Nat.card {C // Q C} : ℝ) + Nat.card {C // ¬ Q C} = Nat.card A := by
    exact_mod_cast SignLaws.card_compl Q
  linarith

variable (G)

/-- For every finite group `G`, every `ε > 0` and every large `n` some irreducible complex
representation of the wreath product of `G` with the symmetric group on `n` letters has
trace zero on more than the share `1 - ε` of all conjugacy classes. -/
theorem wreath_vanishing [Finite G] (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
        (_ : Module.Finite ℂ V) (ρ : Representation ℂ (Wr G n) V),
      IsSimpleModule (MonoidAlgebra ℂ (Wr G n)) ρ.asModule ∧
      (1-ε) * (Nat.card (ConjClasses (Wr G n)) : ℝ) <
        (Nat.card {C : ConjClasses (Wr G n) // ∀ g, ConjClasses.mk g = C →
          LinearMap.trace ℂ V (ρ g) = 0} : ℝ) := by
  obtain ⟨m,h⟩ := few_classes (G:=G) (half_pos hε)
  filter_upwards [h,eventually_gt_atTop 0] with n hn h0
  obtain ⟨V,ad,mo,fd,ρ,si,tr,_⟩ := Hopkins.trace_realisation h0 (box_valid h0)
  refine ⟨V,ad,mo,fd,ρ.comp (proj G n),pull_simple _ (proj_surjective G n) ρ si,?_⟩
  apply share_of_few
  have pos : 0 < (Nat.card (ConjClasses (Wr G n)):ℝ) := by exact_mod_cast Nat.card_pos
  refine lt_of_le_of_lt (le_trans ?_ hn) (by nlinarith)
  refine Nat.cast_le.mpr (Nat.card_le_card_of_injective (fun C => ⟨C.1,?_⟩)
    fun C D e => Subtype.ext (Subtype.mk.inj e))
  intro x hx
  by_contra av
  apply C.2
  intro g hg
  rw [← hx] at hg
  obtain ⟨z,hz⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hg)
  change LinearMap.trace ℂ V (ρ (proj G n g)) = 0
  have e : LinearMap.trace ℂ V (ρ (proj G n g)) = LinearMap.trace ℂ V (ρ (proj G n x)) := by
    have t := trace_conj (ρ.comp (proj G n)) g z
    rw [hz] at t
    exact t.symm
  rw [e,tr]
  have := box_vanish h0 (valid x.right) av
  exact_mod_cast this

/-- The same for the subgroup of the elements whose product of signs is one. -/
theorem kernel_vanishing [Finite G] (ψ : G →* ℤˣ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
        (_ : Module.Finite ℂ V) (ρ : Representation ℂ (sgn ψ n).ker V),
      IsSimpleModule (MonoidAlgebra ℂ (sgn ψ n).ker) ρ.asModule ∧
      (1-ε) * (Nat.card (ConjClasses (sgn ψ n).ker) : ℝ) <
        (Nat.card {C : ConjClasses (sgn ψ n).ker // ∀ g, ConjClasses.mk g = C →
          LinearMap.trace ℂ V (ρ g) = 0} : ℝ) := by
  have e8 : 0 < ε/8 := by linarith
  obtain ⟨m,h⟩ := few_classes (G:=G) e8
  filter_upwards [h,eventually_gt_atTop 0] with n hn h0
  obtain ⟨V,ad,mo,fd,ρ,si,tr,_⟩ := Hopkins.trace_realisation h0 (box_valid h0)
  refine ⟨V,ad,mo,fd,ρ.comp ((proj G n).comp (sgn ψ n).ker.subtype),
    pull_simple _ (sgn_surjective ψ n) ρ si,?_⟩
  apply share_of_few
  have pos : 0 < (Nat.card (ConjClasses (sgn ψ n).ker):ℝ) := by exact_mod_cast Nat.card_pos
  let B : ConjClasses (Wr G n) → Prop := fun C => ∀ x, ConjClasses.mk x = C →
        avoids (cut n) m (profile x.right)
  have over : (Nat.card {D // B (IndexTwo.full (sgn ψ n) D)}:ℝ) ≤ 2 * Nat.card {C // B C} := by
    exact_mod_cast IndexTwo.over_le (ε:=sgn ψ n) B
  have half : (Nat.card (ConjClasses (Wr G n)):ℝ) ≤ 2 * Nat.card (ConjClasses (sgn ψ n).ker) := by
    exact_mod_cast IndexTwo.classes_le (ε:=sgn ψ n)
  have t := mul_le_mul_of_nonneg_left half e8.le
  have hn' : (Nat.card {C // B C}:ℝ) ≤ ε/8 * Nat.card (ConjClasses (Wr G n)) := hn
  have ep : 0 < ε * Nat.card (ConjClasses (sgn ψ n).ker) := mul_pos hε pos
  refine lt_of_le_of_lt (le_trans ?_ over) (by linarith)
  refine Nat.cast_le.mpr (Nat.card_le_card_of_injective (fun C => ⟨C.1,?_⟩)
    fun C D e => Subtype.ext (Subtype.mk.inj e))
  intro x hx
  by_contra av
  apply C.2
  intro g hg
  rw [← hg] at hx
  obtain ⟨z,hz⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hx)
  change LinearMap.trace ℂ V (ρ (proj G n g)) = 0
  have e : LinearMap.trace ℂ V (ρ (proj G n g)) = LinearMap.trace ℂ V (ρ (proj G n x)) := by
    change _ = (g : Wr G n) at hz
    have t := trace_conj (ρ.comp (proj G n)) x z
    rw [hz] at t
    exact t
  rw [e,tr]
  have := box_vanish h0 (valid x.right) av
  exact_mod_cast this

end SignLaws.Wreath

namespace SignLaws

/-- For every finite group `G`, every `ε > 0` and every large `n` some irreducible complex
representation of the wreath product of `G` with the symmetric group on `n` letters has
trace zero on more than the share `1 - ε` of all conjugacy classes. The group of order two
gives the Weyl groups of type B. -/
theorem wreath_zeros (G : Type) [Group G] [Finite G] (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
        (_ : Module.Finite ℂ V)
        (ρ : Representation ℂ ((Fin n → G) ⋊[mulAutArrow] Perm (Fin n)) V),
      IsSimpleModule (MonoidAlgebra ℂ ((Fin n → G) ⋊[mulAutArrow] Perm (Fin n))) ρ.asModule ∧
      (1-ε) * (Nat.card (ConjClasses ((Fin n → G) ⋊[mulAutArrow] Perm (Fin n))) : ℝ) <
        (Nat.card {C : ConjClasses ((Fin n → G) ⋊[mulAutArrow] Perm (Fin n)) //
          ∀ g, ConjClasses.mk g = C → LinearMap.trace ℂ V (ρ g) = 0} : ℝ) :=
  Wreath.wreath_vanishing G ε hε

/-- The same for the signed permutations whose number of minus signs is even, the Weyl
groups of type D. -/
theorem even_signed_zeros (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ D : Subgroup ((Fin n → ℤˣ) ⋊[mulAutArrow] Perm (Fin n)),
      (∀ x, x ∈ D ↔ ∏ i, x.left i = 1) →
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
        (_ : Module.Finite ℂ V) (ρ : Representation ℂ D V),
      IsSimpleModule (MonoidAlgebra ℂ D) ρ.asModule ∧
      (1-ε) * (Nat.card (ConjClasses D) : ℝ) <
        (Nat.card {C : ConjClasses D // ∀ g, ConjClasses.mk g = C →
          LinearMap.trace ℂ V (ρ g) = 0} : ℝ) := by
  refine (Wreath.kernel_vanishing ℤˣ (MonoidHom.id ℤˣ) ε hε).mono fun n h D hD => ?_
  have e : D = (Wreath.sgn (MonoidHom.id ℤˣ) n).ker := by
    ext x
    rw [hD,MonoidHom.mem_ker]
    rfl
  subst e
  exact h

end SignLaws
