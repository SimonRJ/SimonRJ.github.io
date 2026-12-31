import SignLaws.Clifford
import SignLaws.Count

/-!
# The alternating groups

For every `ε > 0` and every large `n` the alternating group has an irreducible
complex representation with negative traces on more than the share `1 - ε` of
its conjugacy classes, and one with vanishing traces on more than this share.
-/
noncomputable section
open Equiv Equiv.Perm Filter OPAC038 OPAC038.SignCharacter
namespace SignLaws

variable {n : ℕ}

theorem card_compl {α : Type} [Finite α] (P : α → Prop) :
    Nat.card {x // P x} + Nat.card {x // ¬ P x} = Nat.card α := by
  classical
  letI := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl]
  have := Fintype.card_subtype_le P
  omega

/-- If a property holds on all but few classes of the symmetric group, the
corresponding property holds on all but few classes of the alternating group. -/
theorem transfer {τ : Perm (Fin n)} (hτ : sign τ = -1) {δ ε : ℝ} (hd : 4*δ ≤ ε)
    (B : Classes n → Prop) (Q : AltClasses n → Prop)
    (h : (Nat.card {C // B C} : ℝ) < δ * Nat.card (Classes n))
    (hQ : ∀ D, ¬ B (full D) → Q D) :
    (1-ε) * (Nat.card (AltClasses n) : ℝ) < Nat.card {D // Q D} := by
  have c : (Nat.card {D // Q D} : ℝ) + Nat.card {D // ¬ Q D} = Nat.card (AltClasses n) := by
    exact_mod_cast card_compl Q
  have b : (Nat.card {D // ¬ Q D} : ℝ) ≤ 2 * Nat.card {C : Classes n // B C} := by
    have t : Nat.card {D // ¬ Q D} ≤ Nat.card {D : AltClasses n // B (full D)} :=
      Nat.card_le_card_of_injective
        (fun D => ⟨D.1,by by_contra k; exact D.2 (hQ D.1 k)⟩)
        (fun C D h => Subtype.ext (Subtype.mk.inj h))
    exact_mod_cast t.trans (card_over hτ B)
  have m : (Nat.card (Classes n) : ℝ) ≤ 2 * Nat.card (AltClasses n) := by
    exact_mod_cast alt_many n
  have a0 : (0:ℝ) ≤ Nat.card (AltClasses n) := Nat.cast_nonneg _
  have d0 : 0 < δ := by
    by_contra! k
    have : (0:ℝ) ≤ Nat.card {C : Classes n // B C} := Nat.cast_nonneg _
    have := mul_nonpos_of_nonpos_of_nonneg k (Nat.cast_nonneg (α:=ℝ) (Nat.card (Classes n)))
    linarith
  nlinarith [mul_le_mul_of_nonneg_left m d0.le,mul_le_mul_of_nonneg_right hd a0]

theorem few_bad (P : Classes n → Prop) {δ : ℝ}
    (h : (1-δ) * (Nat.card (Classes n) : ℝ) < Nat.card {C // P C}) :
    (Nat.card {C // ¬ P C} : ℝ) < δ * Nat.card (Classes n) := by
  have c : (Nat.card {C // P C} : ℝ) + Nat.card {C // ¬ P C} = Nat.card (Classes n) := by
    exact_mod_cast card_compl P
  linarith

theorem exists_odd (hn : 2 ≤ n) : ∃ τ : Perm (Fin n), sign τ = -1 :=
  ⟨swap ⟨0,by omega⟩ ⟨1,by omega⟩,sign_swap (by simp)⟩

/-- For every `ε > 0` and every large `n` some irreducible complex
representation of the alternating group has a negative trace on more than the
share `1 - ε` of all conjugacy classes. -/
theorem alternating_negative (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
        (_ : Module.Finite ℂ V) (ρ : Representation ℂ (alternatingGroup (Fin n)) V),
      IsSimpleModule (MonoidAlgebra ℂ (alternatingGroup (Fin n))) ρ.asModule ∧
      (1-ε) * (Nat.card (ConjClasses (alternatingGroup (Fin n))) : ℝ) <
        (Nat.card {C : ConjClasses (alternatingGroup (Fin n)) // ∀ g, ConjClasses.mk g = C →
          (LinearMap.trace ℂ V (ρ g)).im = 0 ∧ (LinearMap.trace ℂ V (ρ g)).re < 0} : ℝ) := by
  have dp : 0 < min (ε/4) (1/4:ℝ) := lt_min (by linarith) (by norm_num)
  filter_upwards [Hopkins.Standard.negative _ dp,many_odd,eventually_ge_atTop 2] with n h odd hn
  obtain ⟨V,ad,mo,fd,ρ,si,big⟩ := h
  obtain ⟨τ,hτ⟩ := exists_odd hn
  have bad := few_bad _ big
  have ex : ∃ C : Classes n, Parity.oddClass C ∧ ∀ g, ConjClasses.mk g = C →
      (LinearMap.trace ℂ V (ρ g)).im = 0 ∧ (LinearMap.trace ℂ V (ρ g)).re < 0 := by
    by_contra! k
    have le : Nat.card {C : Classes n // Parity.oddClass C} ≤
        Nat.card {C : Classes n // ¬ ∀ g, ConjClasses.mk g = C →
          (LinearMap.trace ℂ V (ρ g)).im = 0 ∧ (LinearMap.trace ℂ V (ρ g)).re < 0} := by
      refine Nat.card_le_card_of_injective (fun C => ⟨C.1,fun all => ?_⟩)
        (fun C D h => Subtype.ext (Subtype.mk.inj h))
      obtain ⟨g,hg,h1⟩ := k C.1 C.2
      exact absurd (all g hg).2 (not_lt.mpr (h1 (all g hg).1))
    have le' : (Nat.card {C : Classes n // Parity.oddClass C} : ℝ) ≤ _ := Nat.cast_le.mpr le
    have := mul_le_mul_of_nonneg_right (min_le_right (ε/4) (1/4:ℝ))
      (Nat.cast_nonneg (α:=ℝ) (Nat.card (Classes n)))
    linarith
  obtain ⟨C,oc,hC⟩ := ex
  have hs : sign (representative C) = -1 := by
    rcases Int.units_eq_one_or (sign (representative C)) with s|s
    · unfold Parity.oddClass at oc; rw [s] at oc; exact absurd oc (by decide)
    · exact s
  have ne : LinearMap.trace ℂ V (ρ (representative C)) ≠ 0 := by
    intro z
    have := (hC _ (mk_repr C)).2
    rw [z] at this
    exact lt_irrefl _ this
  refine ⟨V,ad,mo,fd,res (alternatingGroup (Fin n)) ρ,res_simple (ε:=sign) si hs ne,?_⟩
  refine transfer hτ (by have := min_le_left (ε/4) (1/4:ℝ); linarith) _ _ bad ?_
  intro D hD g hg
  rw [not_not] at hD
  exact hD g (by rw [← hg,full_mk])

/-- The same for the trace zero. -/
theorem alternating_vanishing (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
        (_ : Module.Finite ℂ V) (ρ : Representation ℂ (alternatingGroup (Fin n)) V),
      IsSimpleModule (MonoidAlgebra ℂ (alternatingGroup (Fin n))) ρ.asModule ∧
      (1-ε) * (Nat.card (ConjClasses (alternatingGroup (Fin n))) : ℝ) <
        (Nat.card {C : ConjClasses (alternatingGroup (Fin n)) // ∀ g, ConjClasses.mk g = C →
          LinearMap.trace ℂ V (ρ g) = 0} : ℝ) := by
  have dp : 0 < ε/8 := by linarith
  filter_upwards [Hopkins.Standard.vanishing _ dp,noTwo_limit.eventually_lt_const dp,
    eventually_ge_atTop 2] with n h two hn
  obtain ⟨V,ad,mo,fd,ρ,si,big⟩ := h
  obtain ⟨τ,hτ⟩ := exists_odd hn
  have bad := few_bad _ big
  haveI : Nonempty (Classes n) := ⟨ConjClasses.mk 1⟩
  have pos : (0:ℝ) < Nat.card (Classes n) := by exact_mod_cast Nat.card_pos
  rw [div_lt_iff₀ pos] at two
  let Z : Classes n → Prop := fun C => ∀ g, ConjClasses.mk g = C → LinearMap.trace ℂ V (ρ g) = 0
  let T : Classes n → Prop := fun C => profile (representative C) 2 = 0
  have both : (Nat.card {C : Classes n // ¬ Z C ∨ T C} : ℝ) < ε/4 * Nat.card (Classes n) := by
    have le : Nat.card {C : Classes n // ¬ Z C ∨ T C} ≤
        Nat.card {C : Classes n // ¬ Z C} + Nat.card {C : Classes n // T C} := by
      classical
      letI := Fintype.ofFinite (Classes n)
      rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
      exact Fintype.card_subtype_or _ _
    have le' : (Nat.card {C : Classes n // ¬ Z C ∨ T C} : ℝ) ≤
        Nat.card {C : Classes n // ¬ Z C} + noTwo n := by exact_mod_cast le
    have b : (Nat.card {C : Classes n // ¬ Z C} : ℝ) < ε/8 * Nat.card (Classes n) := bad
    linarith
  by_cases red : ∃ W : Submodule ℂ V, Stable sign ρ W ∧ W ≠ ⊥ ∧ W ≠ ⊤
  · obtain ⟨W,hW,h0,h1⟩ := red
    refine ⟨W,inferInstance,inferInstance,inferInstance,sub hW,sub_simple si hW hτ h0 h1,?_⟩
    refine transfer hτ (by linarith) (fun C => ¬ Z C ∨ T C) _ both ?_
    intro D hD g hg
    obtain ⟨zero',two⟩ := not_or.mp hD
    have zero := not_not.mp zero'
    subst hg
    rw [full_mk] at zero two
    have t : profile (g : Perm (Fin n)) 2 ≠ 0 := by
      intro k
      exact two (by show profile _ 2 = 0; rw [class_profile]; exact k)
    obtain ⟨c,hc,com⟩ := odd_commuting t
    have k : ((g : Perm (Fin n))) = c⁻¹ * g * c := by
      nth_rw 2 [← com]
      group
    have tr := trace_inside si hW hc h0 h1 g g k
    rw [zero _ rfl] at tr
    have : (2:ℂ) * LinearMap.trace ℂ W (sub hW g) = 0 := by rw [two_mul]; exact tr.symm
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  · refine ⟨V,ad,mo,fd,res (alternatingGroup (Fin n)) ρ,?_,?_⟩
    · refine Schur.simple_of_subspaces _ (subspaces_of_simple ρ si).1 fun U hU => ?_
      by_contra! k
      exact red ⟨U,fun g hg x hx => hU ⟨g,mem_alternatingGroup.mpr hg⟩ x hx,k.1,k.2⟩
    · refine transfer hτ (by linarith) (fun C => ¬ Z C ∨ T C) _ both ?_
      intro D hD g hg
      exact not_not.mp (not_or.mp hD).1 g (by rw [← hg,full_mk])

end SignLaws
