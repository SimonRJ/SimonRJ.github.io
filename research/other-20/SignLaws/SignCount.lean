import Hopkins.ContourPattern

/-!
# Counting columns with any property

If a property holds for all late columns along every convergent typical
sequence, then its share among the columns is asymptotically at least the
probability of the corresponding event for the random series. This is the
transfer of `Hopkins.CountingTransfer` for an arbitrary property.
-/
noncomputable section
open MeasureTheory Filter Topology OPAC038 OPAC038.Singletons Hopkins
namespace SignLaws

/-- The property `V` holds eventually along every typical sequence with limit `x`. -/
def Input (s : ℕ → ℝ) (x : ℕ → ℝ) (V typ : ℕ → (ℕ → ℕ) → Prop) : Prop :=
  ∀ m : ℕ → ℕ, StrictMono m → ∀ f : ℕ → ℕ → ℕ,
    (∀ i, f i ∈ columns (m i)) → (∀ i, typ (m i) (f i)) →
    ProfileLimit s x m f → ∀ᶠ i in atTop, V (m i) (f i)

private def Cert (α B : ℝ) (V typ : ℕ → (ℕ → ℕ) → Prop) (l : ℕ) (y : ℕ → ℝ) : Prop :=
  ∀ n ≥ l, ∀ f ∈ columns n, typ n f → (∀ k, normalized α n f k ≤ B) →
    (∀ t ∈ questions l, Pass (normalized α n f) t ↔ Pass y t) → V n f

private theorem cert_tests (α B : ℝ) (V typ : ℕ → (ℕ → ℕ) → Prop)
    (l : ℕ) (x y : ℕ → ℝ) (h : ∀ t ∈ questions l, Pass x t ↔ Pass y t)
    (hx : Cert α B V typ l x) : Cert α B V typ l y := by
  intro n hn f hf ht hb he
  exact hx n hn f hf ht hb (fun t ht => (he t ht).trans (h t ht).symm)

private theorem eventually_cert {α : ℝ} (B : ℝ) {x : ℕ → ℝ} {V typ : ℕ → (ℕ → ℕ) → Prop}
    (h : Input (rootScale α) x V typ) :
    ∀ᶠ l in atTop, Cert α B V typ l (fun k => x k / k) := by
  by_contra hn
  have fail := frequently_atTop.mp (not_eventually.mp hn)
  have bad (i : ℕ) : ∃ l ≥ i, ∃ n ≥ l, ∃ f ∈ columns n, typ n f ∧
      (∀ k, normalized α n f k ≤ B) ∧
      (∀ t ∈ questions l, Pass (normalized α n f) t ↔ Pass (fun k => x k / k) t) ∧
      ¬ V n f := by
    obtain ⟨l,hl,hl'⟩ := fail i
    unfold Cert at hl'
    push_neg at hl'
    obtain ⟨n,hn,f,hf,ht,hb,he,hv⟩ := hl'
    exact ⟨l,hl,n,hn,f,hf,ht,hb,he,hv⟩
  choose l hl n hn' f hf ht hb he hv using bad
  have ltend : Tendsto l atTop atTop := tendsto_atTop_mono hl tendsto_id
  have ntend : Tendsto n atTop atTop := tendsto_atTop_mono hn' ltend
  obtain ⟨φ,hφ,hmono⟩ := strictMono_subseq_of_tendsto_atTop ntend
  have hlim : ProfileLimit (rootScale α) x (n ∘ φ) (f ∘ φ) := by
    refine ⟨?_,B,fun i k => hb (φ i) k⟩
    intro k hk
    apply coordinates_of_tests (g := fun i => normalized α (n (φ i)) (f (φ i)))
      (y := fun k => x k / k) _ k hk
    intro t
    filter_upwards [(ltend.comp hφ.tendsto_atTop).eventually (questions_exhaust t)] with i hi
    exact he (φ i) t hi
  obtain ⟨i, hi⟩ := (h _ hmono _ (fun i => hf (φ i)) (fun i => ht (φ i)) hlim).exists
  exact hv (φ i) hi

private theorem three {A : Type*} {a b c d : A → Bool} {l : List A}
    (h : ∀ f ∈ l, a f = true → b f = true ∨ c f = true ∨ d f = true) :
    (l.filter a).length ≤ (l.filter b).length + (l.filter c).length + (l.filter d).length := by
  induction l with
  | nil => simp
  | cons f l ih =>
    have ht := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    have hf := h f (List.mem_cons_self ..)
    cases ha : a f <;> cases hb : b f <;> cases hc : c f <;> cases hd : d f <;>
      simp [ha,hb,hc,hd] at hf ⊢ <;> omega

private theorem cert_count (α B : ℝ) (V typ : ℕ → (ℕ → ℕ) → Prop) {l n : ℕ} (hn : l ≤ n) :
    columnMass n (fun f => Cert α B V typ l (normalized α n f)) ≤
    columnMass n (V n) + columnMass n (fun f => ¬ typ n f) +
      columnMass n (fun f => ∃ k, B < normalized α n f k) := by
  classical
  unfold columnMass
  rw [← add_div,← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← Nat.cast_add, ← Nat.cast_add]
  apply Nat.cast_le.mpr
  apply three
  intro f hf he
  simp only [decide_eq_true_eq] at he ⊢
  by_cases ht : typ n f
  · by_cases hb : ∃ k, B < normalized α n f k
    · exact Or.inr (Or.inr hb)
    · exact Or.inl (he n hn f hf ht (fun k => le_of_not_gt (fun h => hb ⟨k,h⟩))
        (fun _ _ => Iff.rfl))
  · exact Or.inr (Or.inl ht)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℕ → ℝ} {α : ℝ}

theorem count_transfer {S : Set Ω} {V typ : ℕ → (ℕ → ℕ) → Prop} {b : ℝ}
    (hα : 0 < α) (hr : PartitionRatio α)
    (hx : ExpLaw μ (fun ω k => X ω k / k))
    (ht : Tendsto (fun n => columnMass n (fun f => ¬ typ n f)) atTop (𝓝 0))
    (hd : ∀ᵐ ω ∂μ, ω ∈ S → Input (rootScale α) (X ω) V typ)
    (hb : b < μ.real S) :
    ∀ᶠ n in atTop, b < columnMass n (V n) := by
  obtain ⟨d,hbd,hds⟩ := exists_between hb
  obtain ⟨e,hde,hes⟩ := exists_between hds
  obtain ⟨B,_,hB⟩ := multiplicity_tight hα (sub_pos.mpr hbd)
  let Y := fun (ω : Ω) (k : ℕ) => X ω k / k
  let E := fun l => {ω | Cert α B V typ l (Y ω)}
  have he : ∀ᶠ l in atTop, e < μ.real (E l) := by
    apply eventual_lower hes
    filter_upwards [hd] with ω hω
    intro hw
    exact eventually_cert B (hω hw)
  obtain ⟨l,hl⟩ := he.exists
  have law := boolean_limit hx.1 (test_law hα hr hx) (questions l)
    (Cert α B V typ l) (cert_tests α B V typ l)
  have ev' := law.eventually (lt_mem_nhds hl)
  filter_upwards [eventually_ge_atTop l, ev', ht.eventually_lt_const (sub_pos.mpr hde)]
    with n hn hcert ht'
  have hcount := cert_count α B V typ hn
  linarith only [hcount,hcert,ht',hB n]

/-- Samples with a pair of saddles for which the product of the two polynomials is
negative (`true`) or positive (`false`). -/
def Side (neg : Bool) (q L j : ℕ) : Set (ℕ → ℝ) :=
  {ω | ∃ u v, PairAt (exponentialX ω) q j u v ∧
    if neg then chebU u (L-1) * chebCube v (L-3) < 0 else 0 < chebU u (L-1) * chebCube v (L-3)}

/-- The entries of one sign in the row. -/
def Signed (neg : Bool) (q L j n : ℕ) (f : ℕ → ℕ) : Prop :=
  if neg then Character.value n (actualRow q L j n) f < 0
  else 0 < Character.value n (actualRow q L j n) f

/-- The sign theorem along typical sequences. -/
theorem side_input (neg : Bool) {q L j : ℕ} (hq : 1 ≤ q) (hL : 3 ≤ L) (hj : 2 ≤ j) :
    ∀ᵐ ω ∂model, ω ∈ Side neg q L j → Input (rootScale Limit.alpha) (exponentialX ω)
      (Signed neg q L j) (prepared Tilt.ExactDegree.excluded q L j) := by
  filter_upwards [cluster_sign q hq L hL j hj] with ω h
  rintro ⟨u,v,ha,hs⟩ m hm f hf ht hl
  cases neg
  · simp only [Bool.false_eq_true,if_false] at hs
    filter_upwards [h u v ha hs.ne' m hm f hf (typical_sequence hj hm hf ht) hl] with i hi
    have := pos_of_mul_pos_right hi hs.le
    simp only [Signed,Bool.false_eq_true,if_false]
    exact_mod_cast this
  · simp only [if_true] at hs
    filter_upwards [h u v ha hs.ne m hm f hf (typical_sequence hj hm hf ht) hl] with i hi
    have := neg_of_mul_pos_right hi hs.le
    simp only [Signed,if_true]
    exact_mod_cast this

theorem side_share (neg : Bool) {q L j : ℕ} (hq : 1 ≤ q) (hL : 3 ≤ L) (hj : 2 ≤ j) {b : ℝ}
    (hb : b < model.real (Side neg q L j)) :
    ∀ᶠ n in atTop, b < columnMass n (Signed neg q L j n) :=
  count_transfer (X := exponentialX) Limit.alpha_pos paper_partition_ratio
    model_law (paper_prepared q L j hj) (side_input neg hq hL hj) hb

theorem mass_add_le (q L j n : ℕ) :
    columnMass n (Signed true q L j n) + columnMass n (Signed false q L j n) ≤ 1 := by
  classical
  unfold columnMass
  rw [← add_div,div_le_one (Limit.positive_p n),← Nat.cast_add]
  have key (l : List (ℕ → ℕ)) : (l.filter fun f => decide (Signed true q L j n f)).length +
      (l.filter fun f => decide (Signed false q L j n f)).length ≤ l.length := by
    induction l with
    | nil => simp
    | cons f l ih =>
      have : ¬ (Signed true q L j n f ∧ Signed false q L j n f) := by
        simp only [Signed,if_true,Bool.false_eq_true,if_false]; omega
      by_cases a : Signed true q L j n f <;> by_cases b : Signed false q L j n f <;>
        simp [a,b] at this ⊢ <;> omega
  exact_mod_cast key (columns n)

/-- The two events cannot have total probability above one. -/
theorem side_add_le {q L j : ℕ} (hq : 1 ≤ q) (hL : 3 ≤ L) (hj : 2 ≤ j) :
    model.real (Side true q L j) + model.real (Side false q L j) ≤ 1 := by
  by_contra! h
  let e := (model.real (Side true q L j) + model.real (Side false q L j) - 1)/2
  have e0 : 0 < e := by unfold e; linarith
  obtain ⟨n,h1,h2⟩ := ((side_share true hq hL hj (show model.real (Side true q L j) - e < _ by
    linarith)).and (side_share false hq hL hj (show model.real (Side false q L j) - e < _ by
    linarith))).exists
  have := mass_add_le q L j n
  unfold e at h1 h2
  linarith

end SignLaws
