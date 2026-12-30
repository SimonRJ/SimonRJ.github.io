import Contour.OutsidePadded

/-!
# Collisions on the actual angular lists

Equal angles at distinct positions in a tied block make the actual
density vanish on the entire torus. This also handles repeats after
selecting the retained entries, subtracting a common pivot and dividing
by a positive scale. We do not infer collision from the zero padding.
-/
noncomputable section
variable [Contour.Tilt.Setup]
open MeasureTheory Finset Real UnitAddTorus
namespace Contour.Torus.Iterated.Fitted.Outside
open OPAC038 OPAC038.Torus OPAC038.Torus.Iterated OPAC038.Torus.Iterated.Fitted OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Clipped Spin
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

variable {a : Sample} {f : ℕ → ℕ} {c : ℝ}

theorem pack_suffix (x : Circles a) (i : Fin a.tail.length) (b : Fin (laterDim a i)) :
    (pack a x).2 ((byBlock a).symm ⟨i,b⟩) = x i.succ b := by
  rw [pack_apply]
  exact congrArg (fun z : Key (laterDim a) => x z.1.succ z.2)
    ((byBlock a).apply_symm_apply ⟨i,b⟩)

theorem raw_split (D : Angles a) (f : ℕ → ℕ) (z : Space a) :
    rawF a f D (rank_eq a) z = wallAt D z.1 z.2 * regularAt f D z.1 z.2 := by
  unfold rawF chart Stage.density
  rw [weight_split (row:=a.row) a.len,mul_assoc]
  rfl

namespace Geometry
variable (g : Geometry a) {x : Circles a}

theorem wall_zero_of_collision (tie : Tied g.D g.scales)
    (i : Index a) {j k : Fin (width a i)} (hne : j ≠ k) (h : x i j = x i k) :
    wallAt g.D (pack a x).1 (pack a x).2 = 0 := by
  cases i using Fin.cases with
  | zero =>
    rw [pack_apply]
    exact left_zero tie _ _ j k hne h
  | succ i =>
    let u := (byBlock a).symm ⟨i,j⟩
    let v := (byBlock a).symm ⟨i,k⟩
    have ne : u ≠ v := by
      intro he
      have p : (⟨i,j⟩ : Key (laterDim a)) = ⟨i,k⟩ := (byBlock a).symm.injective he
      exact hne (eq_of_heq (Sigma.mk.inj p).2)
    have same : (byBlock a u).1 = (byBlock a v).1 := by
      simp only [u,v,Equiv.apply_symm_apply]
    apply right_zero tie _ _ u v ne same
    exact (pack_suffix x i j).trans (h.trans (pack_suffix x i k).symm)

/-- This uses all labels in each physical block and requires neither a
regular column nor a restriction to any particular cell. -/
theorem raw_zero_of_collision (tie : Tied g.D g.scales)
    (i : Index a) {j k : Fin (width a i)} (hne : j ≠ k) (h : x i j = x i k) :
    rawF a f g.D (rank_eq a) (pack a x) = 0 := by
  rw [raw_split,g.wall_zero_of_collision tie i hne h,zero_mul]

theorem injective_of_raw_ne (tie : Tied g.D g.scales)
    (hn : rawF a f g.D (rank_eq a) (pack a x) ≠ 0) (i : Index a) :
    Function.Injective (x i) := by
  intro j k h
  by_contra hne
  exact hn (g.raw_zero_of_collision tie i hne h)


/-- A pointwise exterior bound by the padded product for any function. -/
def PaddedBy (G : Circles a → ℝ) (c : ℝ) : Prop :=
  ∀ᵐ x : Circles a, pack a x ∈ g.coreᶜ →
    G x ≤ exp (-7 * Iterated.price (a:=a) (g.deleted x)) * (c * g.paddedProduct x)

theorem padded_of_distinct {G : Circles a → ℝ}
    (inj : ∀ x, G x ≠ 0 → ∀ i, Function.Injective (x i)) (hc : 0 ≤ c)
    (h : ∀ᵐ x : Circles a, pack a x ∈ g.coreᶜ → G x ≠ 0 →
      (∀ i, Function.Injective (x i)) →
      G x ≤ exp (-7 * Iterated.price (a:=a) (g.deleted x)) * (c * g.paddedProduct x)) :
    g.PaddedBy G c := by
  filter_upwards [h] with x hx
  intro he
  by_cases hz : G x = 0
  · rw [hz]
    exact mul_nonneg (exp_pos _).le (mul_nonneg hc
      (prod_nonneg fun i _ => g.unscaled_nn _ i (x i)))
  · exact hx he hz (inj x hz)

theorem PaddedBy.raw {G : Circles a → ℝ} (h : g.PaddedBy G c)
    (le : ∀ x, ‖rawF a f g.D (rank_eq a) (pack a x)‖ ≤ G x) : g.Padded f c := by
  filter_upwards [h] with x hx
  exact fun he => (le x).trans (hx he)

end Geometry
end Contour.Torus.Iterated.Fitted.Outside

