import Hopkins.Certificates
import Hopkins.TestLaw
import Hopkins.Boolean
import Hopkins.Tight
import Hopkins.Outer
import Hopkins.Extremum
import Hopkins.ConcreteCore

/-!
# A direct transfer from finite pattern counts

Rational tests, a cutoff on the maximum multiplicity, and a one-sided
limit inequality suffice. The law at the limit and the finite column
counts need not live on a common probability space.
-/
noncomputable section
namespace Hopkins
open MeasureTheory Filter Topology OPAC038 OPAC038.Singletons OPAC038.Reduction

private theorem three_counts {A : Type*} {a b c d : A → Bool} {l : List A}
    (h : ∀ f ∈ l, a f = true → b f = true ∨ c f = true ∨ d f = true) :
    (l.filter a).length ≤ (l.filter b).length + (l.filter c).length + (l.filter d).length := by
  induction l with
  | nil => simp
  | cons f l ih =>
    have ht := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    have hf := h f (List.mem_cons_self ..)
    cases ha : a f <;> cases hb : b f <;> cases hc : c f <;> cases hd : d f <;>
      simp [ha,hb,hc,hd] at hf ⊢ <;> omega

theorem certificate_count (α B : ℝ) (row : ℕ → List ℕ) (typ : ℕ → (ℕ → ℕ) → Prop)
    {l n : ℕ} (hn : l ≤ n) :
    columnMass n (fun f => Certified α B row typ l (normalized α n f)) ≤
    share n (row n) + columnMass n (fun f => ¬ typ n f) +
      columnMass n (fun f => ∃ k, B < normalized α n f k) := by
  classical
  unfold columnMass share negCount
  rw [← add_div,← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← Nat.cast_add, ← Nat.cast_add]
  apply Nat.cast_le.mpr
  apply three_counts
  intro f hf he
  simp only [decide_eq_true_eq, Character.negative] at he ⊢
  by_cases ht : typ n f
  · by_cases hb : ∃ k, B < normalized α n f k
    · exact Or.inr (Or.inr hb)
    · exact Or.inl (he n hn f hf ht (fun k => le_of_not_gt (fun h => hb ⟨k,h⟩))
        (fun _ _ => Iff.rfl))
  · exact Or.inr (Or.inl ht)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℕ → ℝ} {α : ℝ}

theorem transfer_by_counting {S : Set Ω} {row : ℕ → List ℕ}
    {typ : ℕ → (ℕ → ℕ) → Prop} {b : ℝ}
    (hα : 0 < α) (hr : PartitionRatio α)
    (hx : ExpLaw μ (fun ω k => X ω k / k))
    (ht : Tendsto (fun n => columnMass n (fun f => ¬ typ n f)) atTop (𝓝 0))
    (hd : ∀ᵐ ω ∂μ, ω ∈ S → SignInput (rootScale α) (X ω) row typ)
    (hb : b < μ.real S) :
    ∀ᶠ n in atTop, b < share n (row n) := by
  obtain ⟨d,hbd,hds⟩ := exists_between hb
  obtain ⟨e,hde,hes⟩ := exists_between hds
  obtain ⟨B,_,hB⟩ := multiplicity_tight hα (sub_pos.mpr hbd)
  let Y := fun (ω : Ω) (k : ℕ) => X ω k / k
  let E := fun l => {ω | Certified α B row typ l (Y ω)}
  have he : ∀ᶠ l in atTop, e < μ.real (E l) := by
    apply eventual_lower hes
    filter_upwards [hd] with ω hω
    intro hw
    exact eventually_certified B (hω hw)
  obtain ⟨l,hl⟩ := he.exists
  have law := boolean_limit hx.1 (test_law hα hr hx) (questions l)
    (Certified α B row typ l) (certified_tests α B row typ l)
  have ev' := law.eventually (lt_mem_nhds hl)
  filter_upwards [eventually_ge_atTop l, ev', ht.eventually_lt_const (sub_pos.mpr hde)]
    with n hn hcert ht'
  have hcount := certificate_count α B row typ hn
  linarith only [hcount,hcert,ht',hB n]

/-- The two analytic inputs and the typicality estimate, with the explicit
core and no assumed coupling or measurable saddle-selection predicate. -/
theorem maximum_by_counting [Palette]
    {P : ℕ → ℕ → Ω → ℝ → ℝ → Prop}
    {T : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ) → Prop}
    (hα : 0 < α) (hr : PartitionRatio α)
    (hx : ExpLaw μ (fun ω k => X ω k / k))
    (hk : ∀ᵐ ω ∂μ, CriticalData P ω)
    (ht : ∀ q ≥ 1, ∀ L ≥ 3, ∀ j ≥ 2,
      Tendsto (fun n => columnMass n (fun f => ¬ T q L j n f)) atTop (𝓝 0))
    (hi : ∀ q ≥ 1, ∀ L ≥ 3, ∀ j ≥ 2, ∀ᵐ ω ∂μ, ∀ u v, P q j ω u v →
        chebU u (L-1) * chebCube v (L-3) ≠ 0 →
        IntegralInput (rootScale α) (X ω)
          (fun n => (ratioLayout paperScale paperCore q L j n).row L) (T q L j) L u v) :
    Tendsto maxShare atTop (𝓝 1) := by
  apply maxShare_tendsto
  intro b hb
  obtain ⟨q,hq,L,hL,j,hj,hm⟩ := select_outer hk b hb
  have hd : ∀ᵐ ω ∂μ, ω ∈ Hit P q L j →
      SignInput (rootScale α) (X ω)
        (fun n => (ratioLayout paperScale paperCore q L j n).row L) (T q L j) := by
    filter_upwards [hi q hq L hL j hj] with ω hint
    rintro ⟨u,v,hp,hneg⟩
    exact sign_of_integral (hint u v hp hneg.ne) hneg
  have he := transfer_by_counting hα hr hx (ht q hq L hL j hj) hd hm
  filter_upwards [paper_layout_fits q hq L hL j hj, he] with n hn hn'
  exact ⟨_, Layout.valid hL hn, hn'⟩

end Hopkins
