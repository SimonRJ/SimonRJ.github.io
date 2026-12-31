import Hopkins.Trace

/-!
An extremum over actual irreducible representations. No surjectivity of
the map from valid coefficient rows to irreducible representations is
needed here. The lower bound uses trace realisation and the upper bound
uses the identity class.
-/
namespace Hopkins
open Equiv MeasureTheory Filter Topology OPAC038.SignCharacter

noncomputable def negativeTraces {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (ρ : Representation ℂ (Perm (Fin n)) V) : ℕ :=
  Nat.card {C : ConjClasses (Perm (Fin n)) //
      (LinearMap.trace ℂ V (ρ (representative C))).im = 0 ∧
      (LinearMap.trace ℂ V (ρ (representative C))).re < 0}

def traceScores (n : ℕ) : Set ℝ :=
  {x | ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : Module.Finite ℂ V)
          (ρ : Representation ℂ (Perm (Fin n)) V),
    IsSimpleModule (MonoidAlgebra ℂ (Perm (Fin n))) ρ.asModule ∧
    x = (negativeTraces ρ : ℝ) / (Nat.card (ConjClasses (Perm (Fin n))) : ℝ)}

noncomputable def traceMaximum (n : ℕ) : ℝ := sSup (traceScores n)

theorem identity_exclusion {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (ρ : Representation ℂ (Perm (Fin n)) V) :
    negativeTraces ρ < Nat.card (ConjClasses (Perm (Fin n))) := by
  classical
  letI : Finite (ConjClasses (Perm (Fin n))) := Finite.of_surjective _ ConjClasses.mk_surjective
  letI : Fintype (ConjClasses (Perm (Fin n))) := Fintype.ofFinite _
  have he : representative (ConjClasses.mk (1 : Perm (Fin n))) = 1 :=
    isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp (mk_repr _))
  unfold negativeTraces
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  apply Fintype.card_subtype_lt (x := ConjClasses.mk (1 : Perm (Fin n)))
  intro h
  have bad := h.2
  rw [he,map_one,Module.End.one_eq_id,LinearMap.trace_id,Complex.natCast_re] at bad
  exact (not_lt_of_ge (Nat.cast_nonneg _)) bad

theorem finite_traceScores (n : ℕ) : (traceScores n).Finite := by
  let P := Nat.card (ConjClasses (Perm (Fin n)))
  refine ((Set.finite_Iic P).image (fun k : ℕ => (k : ℝ) / P)).subset ?_
  rintro x ⟨V,ad,mo,fd,ρ,_,hx⟩
  exact ⟨negativeTraces ρ, (identity_exclusion ρ).le, hx.symm⟩

theorem coefficient_maximum_realised {n : ℕ} (hn : 0 < n) : maxShare n ∈ traceScores n := by
  obtain ⟨V,ad,mo,fd,ρ,si,hreal,hval⟩ := attained_by_trace n hn
  refine ⟨V,ad,mo,fd,ρ,si,?_⟩
  unfold negativeTraces
  simp only [hreal,true_and]
  exact hval

theorem traceMaximum_attained {n : ℕ} (hn : 0 < n) : traceMaximum n ∈ traceScores n :=
  Set.Nonempty.csSup_mem ⟨_, coefficient_maximum_realised hn⟩ (finite_traceScores n)

theorem traceMaximum_sandwich {n : ℕ} (hn : 0 < n) :
    maxShare n ≤ traceMaximum n ∧
    traceMaximum n ≤ 1 - 1 / (Nat.card (ConjClasses (Perm (Fin n))) : ℝ) ∧
    traceMaximum n < 1 := by
  refine ⟨le_csSup (finite_traceScores n).bddAbove (coefficient_maximum_realised hn),?_⟩
  obtain ⟨V,ad,mo,fd,ρ,_,hval⟩ := traceMaximum_attained hn
  let P := Nat.card (ConjClasses (Perm (Fin n)))
  have h : negativeTraces ρ + 1 ≤ P := identity_exclusion ρ
  have hp : 0 < (P : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc : (negativeTraces ρ : ℝ) + 1 ≤ (P : ℝ) := by exact_mod_cast h
  have hupper : traceMaximum n ≤ 1 - 1/(P : ℝ) := by
    rw [hval,le_sub_iff_add_le,← add_div,div_le_iff₀ hp,one_mul]
    exact hc
  exact ⟨hupper,hupper.trans_lt (sub_lt_self _ (one_div_pos.mpr hp))⟩

theorem traceMaximum_of_limit (h : Tendsto maxShare atTop (𝓝 1)) :
    Tendsto traceMaximum atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
  · exact (eventually_gt_atTop 0).mono fun _ hn => (traceMaximum_sandwich hn).1
  · exact (eventually_gt_atTop 0).mono fun _ hn => (traceMaximum_sandwich hn).2.2.le

/- The target limit still requires all six inputs. -/
theorem traceMaximum_of_analytic_inputs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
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
          (T q L j) L u v) :
    Tendsto traceMaximum atTop (𝓝 1) :=
  traceMaximum_of_limit (limit_of_analytic_inputs hm hk hs hc ht hi)

end Hopkins
