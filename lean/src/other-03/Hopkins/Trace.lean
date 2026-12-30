import IrreducibleRows
import SchurSign
import SchurCriterion
import VirtualDegree
import VirtualAction
import FermionGram
import Hopkins.ReductionEnd

/-!
The exact representation-theoretic bridge. The facts on irreducible
representations come from the OPAC-038 files `SchurSign` and `IrreducibleRows`. The negative count is taken over conjugacy classes once.
-/

noncomputable section
open Equiv

namespace Hopkins
open Filter Topology MeasureTheory OPAC038 OPAC038.SignCharacter
open OPAC038.Singletons OPAC038.Reduction

theorem total_eq (n : ℕ) : Nat.card (Classes n) = p n := by
  let e : Classes n ≃ {C : Classes n // true = true} :=
    ⟨fun c => ⟨c,rfl⟩, Subtype.val,fun _ => rfl,fun _ => rfl⟩
  rw [Nat.card_congr e]
  simpa [p] using (count_classes n (fun _ => true))

/-- The Frobenius numerator is exactly the number of negative class traces. -/
theorem trace_realisation {n : ℕ} (hn : 0 < n) {row : List ℕ} (hv : Valid n row) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : Module.Finite ℂ V)
        (ρ : Representation ℂ (Perm (Fin n)) V),
      IsSimpleModule (MonoidAlgebra ℂ (Perm (Fin n))) ρ.asModule ∧
      (∀ g, LinearMap.trace ℂ V (ρ g) = (Character.value n row (profile g) : ℂ)) ∧
      Nat.card {C : Classes n // (LinearMap.trace ℂ V (ρ (representative C))).re < 0} =
        negCount n row := by
  obtain ⟨V,add,modul,fd,ρ,nt,si,tr⟩ := frobenius_irreducible n hn row hv
  refine ⟨V,add,modul,fd,ρ,Schur.simple_of_subspaces ρ nt si,tr,?_⟩
  have he := count_classes n (Character.negative n row)
  simp only [Character.negative, decide_eq_true_eq] at he
  unfold negCount
  have ht : (fun C : Classes n => (LinearMap.trace ℂ V (ρ (representative C))).re < 0) =
      (fun C : Classes n => Character.value n row (profile (representative C)) < 0) := by
    funext C
    apply propext
    rw [tr, Complex.intCast_re]
    exact_mod_cast Iff.rfl
  rw [ht, he]

/-- No analytic assumptions enter this equality. The maximum over the
coefficient rows is attained by an actual irreducible representation. -/
theorem attained_by_trace (n : ℕ) (hn : 0 < n) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : Module.Finite ℂ V)
        (ρ : Representation ℂ (Perm (Fin n)) V),
      IsSimpleModule (MonoidAlgebra ℂ (Perm (Fin n))) ρ.asModule ∧
      (∀ g, (LinearMap.trace ℂ V (ρ g)).im = 0) ∧
      maxShare n =
       (Nat.card {C : ConjClasses (Perm (Fin n)) //
         (LinearMap.trace ℂ V (ρ (Classical.choose (ConjClasses.mk_surjective C)))).re < 0} : ℝ) /
         (Nat.card (ConjClasses (Perm (Fin n))) : ℝ) := by
  obtain ⟨row,hv,hr⟩ := maxShare_attained n
  obtain ⟨V,ad,mo,fd,ρ,si,tr,cnt⟩ := trace_realisation hn hv
  refine ⟨V,ad,mo,fd,ρ,si,?_,?_⟩
  · intro g
    rw [tr, Complex.intCast_im]
  · change maxShare n =
       (Nat.card {C : Classes n // (LinearMap.trace ℂ V (ρ (representative C))).re < 0} : ℝ) /
       (Nat.card (Classes n) : ℝ)
    rw [cnt,total_eq,hr,share]

/-- The identity class forbids a completely negative row at any positive degree. -/
theorem finite_count_bound {n : ℕ} (hn : 0 < n) {row : List ℕ} (hv : Valid n row) :
    negCount n row + 1 ≤ p n := by
  have hp := Fermion.identity_nonneg n hn row hv
  have hh : negCount n row < p n := by
    unfold negCount p
    apply List.length_filter_lt_length_iff_exists.mpr
    refine ⟨profile (1 : Perm (Fin n)), (mem_columns n _).2 (valid _), ?_⟩
    simpa only [Character.negative, decide_eq_true_eq, not_lt] using hp
  exact hh

theorem finite_maximum_bound (n : ℕ) (hn : 0 < n) :
    maxShare n ≤ 1 - 1 / (p n : ℝ) ∧ maxShare n < 1 := by
  obtain ⟨row,hv,hr⟩ := maxShare_attained n
  have hp : 0 < (p n : ℝ) := Nat.cast_pos.mpr (p_pos n)
  have h : (negCount n row : ℝ) + 1 ≤ (p n : ℝ) := by
    exact_mod_cast finite_count_bound hn hv
  have hu : maxShare n ≤ 1 - 1 / (p n : ℝ) := by
    rw [hr,share,le_sub_iff_add_le,← add_div,div_le_iff₀ hp,one_mul]
    exact h
  exact ⟨hu,hu.trans_lt (sub_lt_self _ (one_div_pos.mpr hp))⟩

/-- Given convergence of the finite maximum, this yields actual irreducible
representations of the symmetric group for every sufficiently large degree. -/
theorem trace_of_limit (ht : Tendsto maxShare atTop (𝓝 1)) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : Module.Finite ℂ V)
        (ρ : Representation ℂ (Perm (Fin n)) V),
      IsSimpleModule (MonoidAlgebra ℂ (Perm (Fin n))) ρ.asModule ∧
      (∀ g, (LinearMap.trace ℂ V (ρ g)).im = 0) ∧
      1 - ε <
       (Nat.card {C : ConjClasses (Perm (Fin n)) //
         (LinearMap.trace ℂ V (ρ (Classical.choose (ConjClasses.mk_surjective C)))).re < 0} : ℝ) /
         (Nat.card (ConjClasses (Perm (Fin n))) : ℝ) := by
  filter_upwards [eventually_gt_atTop 0, ht.eventually_const_lt (sub_lt_self 1 he)] with n hn h
  obtain ⟨V,ad,mo,fd,ρ,si,tr,hmax⟩ := attained_by_trace n hn
  exact ⟨V,ad,mo,fd,ρ,si,tr,h.trans_eq hmax⟩

/-- Conditional end statement using only ordinary representation and trace
notions in its conclusion. See the hypotheses on the analytic inputs. -/
theorem trace_of_analytic_inputs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {r : ℕ → ℕ → ℝ} {H : ℕ → ℕ → List ℕ} {s : ℕ → ℝ} {X : Ω → ℕ → ℝ}
    {Z : ℕ → Ω → ℕ → ℕ} {P : ℕ → ℕ → Ω → ℝ → ℝ → Prop}
    {T : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ) → Prop}
    (hm : ∀ q L j, MeasurableSet (Hit P q L j))
    (hk : ∀ᵐ ω ∂μ, CriticalData P ω)
    (hs : SamplingInput μ s X Z)
    (hc : CoreInput r H)
    (ht : ∀ q ≥ 1, ∀ L ≥ 3, ∀ j ≥ 2,
      Tendsto (fun n => μ.real {ω | ¬ T q L j n (Z n ω)}) atTop (𝓝 0))
    (hi : ∀ q ≥ 1, ∀ L ≥ 3, ∀ j ≥ 2, ∀ᵐ ω ∂μ, ∀ u v, P q j ω u v →
        chebU u (L-1) * chebCube v (L-3) ≠ 0 →
        IntegralInput s (X ω) (fun n => (ratioLayout r H q L j n).row L)
          (T q L j) L u v) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : Module.Finite ℂ V)
        (ρ : Representation ℂ (Perm (Fin n)) V),
      IsSimpleModule (MonoidAlgebra ℂ (Perm (Fin n))) ρ.asModule ∧
      (∀ g, (LinearMap.trace ℂ V (ρ g)).im = 0) ∧
      1 - ε <
       (Nat.card {C : ConjClasses (Perm (Fin n)) //
         (LinearMap.trace ℂ V (ρ (Classical.choose (ConjClasses.mk_surjective C)))).re < 0} : ℝ) /
         (Nat.card (ConjClasses (Perm (Fin n))) : ℝ) :=
  trace_of_limit (limit_of_analytic_inputs hm hk hs hc ht hi) ε he

end Hopkins
