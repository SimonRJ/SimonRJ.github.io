import Hopkins.Selection
import Hopkins.Max
import Hopkins.Rows

/-!
The hypotheses below are separate proof obligations. They are not axioms.
No declaration in this module asserts that the analytic estimates hold.
-/
namespace Hopkins
open MeasureTheory Filter Topology OPAC038 OPAC038.Singletons OPAC038.Reduction

/-- Core and the two base lengths for a row, with the offset L supplied separately. -/
structure Layout where
  H : List ℕ
  first : ℕ
  second : ℕ

def Layout.row (c : Layout) (L : ℕ) := appended c.H c.first c.second L

def Layout.Fits (c : Layout) (n L : ℕ) : Prop :=
  0 < c.second ∧ c.second + L - 3 ≤ c.first ∧ tailDegree c.first c.second L ≤ n ∧
  Valid (n - tailDegree c.first c.second L) c.H ∧
  ∀ t ∈ c.H, c.first + L - 1 ≤ t

theorem Layout.valid {c : Layout} {n L : ℕ} (hL : 3 ≤ L) (hc : c.Fits n L) :
    Valid n (c.row L) := (appended_valid_iff hL).mpr hc

/-- The convergence and boundedness conditions on the sampled columns.
x k is the unscaled limiting coordinate X_k. -/
def ProfileLimit (s : ℕ → ℝ) (x : ℕ → ℝ) (m : ℕ → ℕ) (f : ℕ → ℕ → ℕ) : Prop :=
  (∀ k : ℕ, 0 < k → Tendsto (fun i => (f i k : ℝ) / s (m i)) atTop (𝓝 (x k / k))) ∧
    ∃ C : ℝ, ∀ i k, (f i k : ℝ) / s (m i) ≤ C

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Uniform columns coupled to the limiting variables. -/
def SamplingInput (μ : Measure Ω) (s : ℕ → ℝ) (X : Ω → ℕ → ℝ)
    (Z : ℕ → Ω → ℕ → ℕ) : Prop :=
  (∀ n, UniformColumn μ n (Z n)) ∧
    ∀ᵐ ω ∂μ, ProfileLimit s (X ω) id (fun n => Z n ω)

/-- Deterministic sequential sign estimate, corresponding to the use of
Theorem 10 on a strict certificate. A full proof of this is outstanding. -/
def SignInput (s : ℕ → ℝ) (x : ℕ → ℝ) (row : ℕ → List ℕ)
    (typ : ℕ → (ℕ → ℕ) → Prop) : Prop :=
  ∀ m : ℕ → ℕ, StrictMono m → ∀ f : ℕ → ℕ → ℕ,
    (∀ i, f i ∈ columns (m i)) → (∀ i, typ (m i) (f i)) →
    ProfileLimit s x m f →
    ∀ᶠ i in atTop, Character.value (m i) (row (m i)) (f i) < 0

theorem eventually_good_or_missed {s x : ℕ → ℝ} {row : ℕ → List ℕ}
    {typ : ℕ → (ℕ → ℕ) → Prop} {Z : ℕ → ℕ → ℕ}
    (hc : ∀ n, Z n ∈ columns n)
    (hlim : ProfileLimit s x id Z)
    (h : SignInput s x row typ) :
    ∀ᶠ n in atTop, Character.value n (row n) (Z n) < 0 ∨ ¬ typ n (Z n) := by
  by_contra hn
  have hfail := frequently_atTop.1 (not_eventually.1 hn)
  obtain ⟨m,hm,hbad⟩ := Nat.exists_strictMono_subsequence (P :=
    fun n => ¬ (Character.value n (row n) (Z n) < 0 ∨ ¬ typ n (Z n)))
    (fun N => hfail (N+1))
  have hs : ProfileLimit s x m (Z ∘ m) := by
    obtain ⟨C,hC⟩ := hlim.2
    exact ⟨fun k hk => (hlim.1 k hk).comp hm.tendsto_atTop,
           C, fun i k => hC (m i) k⟩
  have ht : ∀ i, typ (m i) ((Z ∘ m) i) := fun i =>
    by_contradiction fun hnt => hbad i (Or.inr hnt)
  obtain ⟨i,hi⟩ := (h m hm (Z ∘ m) (fun i => hc (m i)) ht hs).exists
  exact hbad i (Or.inl hi)

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {s : ℕ → ℝ} {X : Ω → ℕ → ℝ}
  {Z : ℕ → Ω → ℕ → ℕ}

/-- Transfer, with no summability hypothesis on the exceptional probabilities. -/
theorem transfer {S : Set Ω} {row : ℕ → List ℕ}
    {typ : ℕ → (ℕ → ℕ) → Prop} {b : ℝ}
    (hs : SamplingInput μ s X Z)
    (ht : Tendsto (fun n => μ.real {ω | ¬ typ n (Z n ω)}) atTop (𝓝 0))
    (hd : ∀ᵐ ω ∂μ, ω ∈ S → SignInput s (X ω) row typ)
    (hb : b < μ.real S) :
    ∀ᶠ n in atTop, b < share n (row n) := by
  obtain ⟨d,hbd,hds⟩ := exists_between hb
  let A (n : ℕ) := {ω | Character.value n (row n) (Z n ω) < 0}
  let B (n : ℕ) := {ω | ¬ typ n (Z n ω)}
  have hall : ∀ᵐ ω ∂μ, ∀ n, Z n ω ∈ columns n :=
    ae_all_iff.mpr fun n => (hs.1 n).1
  have he : ∀ᶠ n in atTop, d < μ.real (A n ∪ B n) := by
    apply eventual_lower (E := fun n => A n ∪ B n) hds
    filter_upwards [hall,hs.2,hd] with ω hc hl hsign
    intro hω
    exact eventually_good_or_missed hc hl (hsign hω)
  filter_upwards [he,ht.eventually_lt_const (sub_pos.mpr hbd)] with n hn hn'
  have ha : μ.real (A n) = share n (row n) := uniform_neg (hs.1 n) (row n)
  have hu := measureReal_union_le (μ := μ) (A n) (B n)
  change μ.real (B n) < d-b at hn'
  linarith only [hn, hn', ha, hu]

/-- The terminal reduction. q, L, j and the row for each n are deterministic.
The four groups of analytic and construction obligations are explicit. -/
theorem limit_of_inputs
    {P : ℕ → ℕ → Ω → ℝ → ℝ → Prop}
    {C : ℕ → ℕ → ℕ → ℕ → Layout}
    {T : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ) → Prop}
    (hp : SaddleInput μ P)
    (hs : SamplingInput μ s X Z)
    (hc : ∀ q ≥ 1, ∀ L ≥ 3, ∀ j ≥ 2,
      ∀ᶠ n in atTop, (C q L j n).Fits n L)
    (ht : ∀ q ≥ 1, ∀ L ≥ 3, ∀ j ≥ 2,
      Tendsto (fun n => μ.real {ω | ¬ T q L j n (Z n ω)}) atTop (𝓝 0))
    (hd : ∀ q ≥ 1, ∀ L ≥ 3, ∀ j ≥ 2, ∀ᵐ ω ∂μ, ω ∈ Hit P q L j →
        SignInput s (X ω) (fun n => (C q L j n).row L) (T q L j)) :
    Tendsto maxShare atTop (𝓝 1) := by
  apply maxShare_tendsto
  intro b hb
  obtain ⟨q,hq,L,hL,j,hj,hm⟩ := select_parameters hp b hb
  have ht' := transfer hs (ht q hq L hL j hj) (hd q hq L hL j hj) hm
  filter_upwards [hc q hq L hL j hj, ht'] with n hn hn'
  exact ⟨_, Layout.valid hL hn, hn'⟩

end Hopkins
