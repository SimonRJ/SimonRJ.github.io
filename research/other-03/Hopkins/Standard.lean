import Hopkins.ContourPattern
import ZTrace

/-!
# The two limits in the words of Mathlib

The statements below use only symbols of Mathlib: permutations of `Fin n`,
their conjugacy classes, representations over the complex numbers and
traces. Nothing defined in this project occurs in them.
-/
noncomputable section
open Filter Equiv OPAC038.SignCharacter
namespace Hopkins.Standard

private theorem trace_class {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Perm (Fin n)) V) {C : ConjClasses (Perm (Fin n))}
    {g : Perm (Fin n)} (h : ConjClasses.mk g = C) :
    LinearMap.trace ℂ V (ρ g) = LinearMap.trace ℂ V (ρ (representative C)) := by
  obtain ⟨c,hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp (h.trans (mk_repr C).symm))
  rw [← hc,map_mul ρ,LinearMap.trace_mul_comm,← map_mul ρ]
  congr 2
  group

/-- For every `ε > 0` and every large `n` some irreducible complex
representation of the symmetric group has a negative trace on more than the
share `1 - ε` of all conjugacy classes. -/
theorem negative (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
        (_ : Module.Finite ℂ V) (ρ : Representation ℂ (Perm (Fin n)) V),
      IsSimpleModule (MonoidAlgebra ℂ (Perm (Fin n))) ρ.asModule ∧
      (1-ε) * (Nat.card (ConjClasses (Perm (Fin n))) : ℝ) <
        (Nat.card {C : ConjClasses (Perm (Fin n)) // ∀ g, ConjClasses.mk g = C →
          (LinearMap.trace ℂ V (ρ g)).im = 0 ∧ (LinearMap.trace ℂ V (ρ g)).re < 0} : ℝ) := by
  filter_upwards [trace_limit.eventually_const_lt (show 1-ε < 1 by linarith only [hε]),
    eventually_gt_atTop 0] with n a hn
  obtain ⟨V,ad,mo,fd,ρ,si,e⟩ := traceMaximum_attained hn
  letI : Finite (ConjClasses (Perm (Fin n))) :=
    Finite.of_surjective _ ConjClasses.mk_surjective
  have pos : (0:ℝ) < Nat.card (ConjClasses (Perm (Fin n))) := by
    exact_mod_cast Nat.card_pos
  refine ⟨V,ad,mo,fd,ρ,si,?_⟩
  rw [e,lt_div_iff₀ pos] at a
  refine a.trans_le ?_
  unfold negativeTraces
  refine Nat.cast_le.mpr (Nat.card_le_card_of_injective
    (fun C => ⟨C.1,fun g hg => by rw [trace_class ρ hg]; exact C.2⟩) ?_)
  intro C D h
  exact Subtype.ext (Subtype.mk.inj h)

/-- The same for the trace zero. -/
theorem vanishing (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
        (_ : Module.Finite ℂ V) (ρ : Representation ℂ (Perm (Fin n)) V),
      IsSimpleModule (MonoidAlgebra ℂ (Perm (Fin n))) ρ.asModule ∧
      (1-ε) * (Nat.card (ConjClasses (Perm (Fin n))) : ℝ) <
        (Nat.card {C : ConjClasses (Perm (Fin n)) // ∀ g, ConjClasses.mk g = C →
          LinearMap.trace ℂ V (ρ g) = 0} : ℝ) := by
  filter_upwards [Zeros.maximum_limit.eventually_const_lt
    (show max 0 (1-ε) < 1 from max_lt one_pos (by linarith only [hε]))] with n a
  have ne : (Zeros.scores n).Nonempty := by
    by_contra! h
    rw [Zeros.maximum,h,Real.sSup_empty] at a
    exact absurd ((le_max_left _ _).trans_lt a) (lt_irrefl _)
  obtain ⟨x,⟨V,ad,mo,fd,ρ,si,e⟩,lt⟩ := exists_lt_of_lt_csSup ne a
  letI : Finite (ConjClasses (Perm (Fin n))) :=
    Finite.of_surjective _ ConjClasses.mk_surjective
  have pos : (0:ℝ) < Nat.card (ConjClasses (Perm (Fin n))) := by
    exact_mod_cast Nat.card_pos
  refine ⟨V,ad,mo,fd,ρ,si,?_⟩
  have b := (le_max_right 0 (1-ε)).trans_lt lt
  rw [e,lt_div_iff₀ pos] at b
  refine b.trans_le ?_
  unfold Zeros.zeroTraces
  refine Nat.cast_le.mpr (Nat.card_le_card_of_injective
    (fun C => ⟨C.1,fun g hg => by rw [trace_class ρ hg]; exact C.2⟩) ?_)
  intro C D h
  exact Subtype.ext (Subtype.mk.inj h)

end Hopkins.Standard
