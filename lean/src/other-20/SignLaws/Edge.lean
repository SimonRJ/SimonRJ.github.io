import SignLaws.Balance
import Contour.Consequences
import Hopkins.Standard

/-!
# Limits on the edge without zeros

The rows made of blocks give irreducible representations of the symmetric
group whose share of negative traces tends to any prescribed `a < 1 - 1/e`,
while the share of vanishing traces tends to zero.
-/
noncomputable section
open Equiv Filter Topology OPAC038 OPAC038.Limit OPAC038.SignCharacter Real
namespace SignLaws

/-- For every `a` with `0 < a < 1 - 1/e`, every `ε > 0` and every large `n` some
irreducible complex representation of the symmetric group has only real traces,
a negative trace on a share of the classes that differs from `a` by less than
`ε`, and the trace zero on a share less than `ε`. -/
theorem edge (a : ℝ) (h0 : 0 < a) (h1 : a < 1 - exp (-1)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
        (_ : Module.Finite ℂ V) (ρ : Representation ℂ (Perm (Fin n)) V),
      IsSimpleModule (MonoidAlgebra ℂ (Perm (Fin n))) ρ.asModule ∧
      (∀ g, (LinearMap.trace ℂ V (ρ g)).im = 0) ∧
      |(Nat.card {C : ConjClasses (Perm (Fin n)) // ∀ g, ConjClasses.mk g = C →
          (LinearMap.trace ℂ V (ρ g)).re < 0} : ℝ) /
        Nat.card (ConjClasses (Perm (Fin n))) - a| < ε ∧
      (Nat.card {C : ConjClasses (Perm (Fin n)) // ∀ g, ConjClasses.mk g = C →
          LinearMap.trace ℂ V (ρ g) = 0} : ℝ) /
        Nat.card (ConjClasses (Perm (Fin n))) < ε := by
  have e1 := exp_pos (-1)
  have pa : 0 < 1-a := by linarith
  let γ := -log (1-a)
  have g0 : 0 < γ := neg_pos.mpr (log_neg pa (by linarith))
  have g1 : γ < 1 := by
    have : -1 < log (1-a) := (lt_log_iff_exp_lt pa).mpr (by linarith)
    show -log (1-a) < 1
    linarith
  have ga : 1 - exp (-γ) = a := by
    show 1 - exp (- -log (1-a)) = a
    rw [neg_neg,exp_log pa]; ring
  obtain ⟨e,spec,_⟩ := Contour.AllRatios.proposition_two γ g0 g1
  have hn := negative_limit g0 g1 spec
  have hz := zero_limit g0 g1 spec
  rw [ga] at hn
  filter_upwards [hz.eventually_lt_const hε,
    (Metric.tendsto_nhds.mp hn) ε hε,spec,eventually_gt_atTop 0] with n z d c n0
  obtain ⟨V,ad,mo,fd,ρ,si,tr,_⟩ := Hopkins.trace_realisation n0 c.2.1
  have cl : ∀ (C : Classes n) (g : Perm (Fin n)), ConjClasses.mk g = C →
      LinearMap.trace ℂ V (ρ g) =
        (Character.value n (e n) (profile (representative C)) : ℂ) := by
    intro C g hg
    rw [tr,← hg,class_profile]
  refine ⟨V,ad,mo,fd,ρ,si,fun g => by rw [tr,Complex.intCast_im],?_,?_⟩
  · have eq : (fun C : Classes n => ∀ g, ConjClasses.mk g = C →
        (LinearMap.trace ℂ V (ρ g)).re < 0) = (fun C => classValue n (e n) C < 0) := by
      funext C
      apply propext
      constructor
      · intro h
        have := h _ (mk_repr C)
        rw [cl C _ (mk_repr C),Complex.intCast_re] at this
        exact_mod_cast this
      · intro h g hg
        rw [cl C g hg,Complex.intCast_re]
        exact_mod_cast h
    rw [eq]
    rw [Real.dist_eq] at d
    exact d
  · have eq : (fun C : Classes n => ∀ g, ConjClasses.mk g = C →
        LinearMap.trace ℂ V (ρ g) = 0) = (fun C => classValue n (e n) C = 0) := by
      funext C
      apply propext
      constructor
      · intro h
        have := h _ (mk_repr C)
        rw [cl C _ (mk_repr C)] at this
        exact_mod_cast this
      · intro h g hg
        rw [cl C g hg]
        exact_mod_cast h
    rw [eq]
    exact z

end SignLaws
