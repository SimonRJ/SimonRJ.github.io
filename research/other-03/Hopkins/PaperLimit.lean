import AllTypical
import AllFlexColumns
import Hopkins.Partitions
import Hopkins.Conditioning
import Hopkins.Model
import Hopkins.SaddleTargets
import Hopkins.CountingTransfer
import Hopkins.ScaleLink

/-!
# Conditional two-premise endpoint for the maximum

Only the large-ratio contour assertion and the sequential sign theorem
remain as hypotheses. Neither has been proved in this development.
The sign hypothesis refers directly to character coefficients. It uses
the actual typical-column estimates, not an unspecified typical set.
-/
noncomputable section
namespace Hopkins
open Filter Topology MeasureTheory OPAC038 OPAC038.Singletons OPAC038.Tilt.ExactDegree

theorem paper_partition_ratio : PartitionRatio Limit.alpha :=
  fun h => Limit.partition_ratio h

theorem excluded_mass_rare :
    Tendsto (fun n => columnMass n (fun f => excluded n f = true)) atTop (𝓝 0) := by
  apply excluded_rare.congr'
  filter_upwards with n
  simp [columnMass, Limit.badShare, Limit.pct]

theorem paper_prepared (q L j : ℕ) (hj : 2 ≤ j) :
    Tendsto (fun n => columnMass n (fun f => ¬ prepared excluded q L j n f)) atTop (𝓝 0) :=
  prepared_limit Limit.alpha_pos paper_partition_ratio excluded excluded_mass_rare q L j hj

/-- The hypotheses on the actual reduced profiles along a sequence. -/
def TypicalSequence (q L j : ℕ) (m : ℕ → ℕ) (f : ℕ → ℕ → ℕ) : Prop :=
  (∀ i, 2 * paperTailDegree q L j (m i) ≤ f i 1 ∧
      excluded (m i - (paperTailDegree q L j (m i) - 1))
        (f i - onesProfile (paperTailDegree q L j (m i) - 1)) = false) ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ᶠ i in atTop,
      let d := paperTailDegree q L j (m i)
      TypicalAt ε (m i - (d - 1)) (f i - onesProfile (d - 1))

theorem typical_sequence {q L j : ℕ} (hj : 2 ≤ j)
    {m : ℕ → ℕ} (hm : StrictMono m) {f : ℕ → ℕ → ℕ}
    (hf : ∀ i, f i ∈ columns (m i))
    (ht : ∀ i, prepared excluded q L j (m i) (f i)) : TypicalSequence q L j m f := by
  refine ⟨fun i => ht i, ?_⟩
  intro ε hp hu
  have hg := (tail_reduced_grows q L j hj).comp hm.tendsto_atTop
  filter_upwards [hg.eventually (lemma_three.2 ε hp hu)] with i hi
  refine hi _ (prepared_profile ((mem_columns _ _).mp (hf i)) (ht i)) ?_
  have h := (ht i).2
  simp only [excluded,Bool.or_eq_false_iff] at h
  exact h.1.1

def actualRow (q L j n : ℕ) :=
  (ratioLayout paperScale paperCore q L j n).row L

/-- OPEN. Large ratios must provide winding loops, the boundary gap,
nonresonance and persistent conjugate pairs for this exponential series. -/
def RandomContourStatement : Prop := ∀ᵐ ω ∂model, LargeRatio (exponentialX ω)

/-- OPEN. The negative case of the cluster sign theorem required here.
There is no conclusion at a zero factor. -/
def ClusterSignStatement : Prop :=
  ∀ q ≥ 1, ∀ L ≥ 3, ∀ j ≥ 2, ∀ᵐ ω ∂model, ∀ u v,
    PairAt (exponentialX ω) q j u v → chebU u (L-1) * chebCube v (L-3) < 0 →
    ∀ m : ℕ → ℕ, StrictMono m → ∀ f : ℕ → ℕ → ℕ,
      (∀ i, f i ∈ columns (m i)) → TypicalSequence q L j m f →
      ProfileLimit (rootScale Limit.alpha) (exponentialX ω) m f →
      ∀ᶠ i in atTop, Character.value (m i) (actualRow q L j (m i)) (f i) < 0

/-- Conditional fixed parameter selection before the degree tends to infinity. -/
theorem fixed_rows_of_two_statements
    (hk : RandomContourStatement) (hi : ClusterSignStatement) (b : ℝ) (hb : b < 1) :
    ∃ q ≥ 1, ∃ L ≥ 3, ∃ j ≥ 2, ∀ᶠ n in atTop,
      Reduction.Valid n (actualRow q L j n) ∧ b < share n (actualRow q L j n) := by
  obtain ⟨q,hq,L,hL,j,hj,hb'⟩ := select_from_contours (X := exponentialX) hk b hb
  let S := {ω | ∃ u v, PairAt (exponentialX ω) q j u v ∧
    chebU u (L-1) * chebCube v (L-3) < 0}
  have hd : ∀ᵐ ω ∂model, ω ∈ S → SignInput (rootScale Limit.alpha) (exponentialX ω)
      (actualRow q L j) (prepared excluded q L j) := by
    filter_upwards [hi q hq L hL j hj] with ω h
    rintro ⟨u,v,ha,hneg⟩ m hm f hf ht hl
    exact h u v ha hneg m hm f hf (typical_sequence hj hm hf ht) hl
  have he := transfer_by_counting (X := exponentialX) Limit.alpha_pos paper_partition_ratio
    model_law (paper_prepared q L j hj) hd hb'
  refine ⟨q,hq,L,hL,j,hj,?_⟩
  filter_upwards [paper_layout_fits q hq L hL j hj,he] with n hn hn'
  exact ⟨Layout.valid hL hn,hn'⟩

theorem coefficient_limit_of_two_statements
    (hk : RandomContourStatement) (hi : ClusterSignStatement) :
    Tendsto maxShare atTop (𝓝 1) := by
  apply maxShare_tendsto
  intro b hb
  obtain ⟨q,_,L,_,j,_,he⟩ := fixed_rows_of_two_statements hk hi b hb
  exact he.mono fun n h => ⟨actualRow q L j n,h⟩

/-- Conditional convergence of the actual irreducible-character maximum. -/
theorem trace_limit_of_two_statements
    (hk : RandomContourStatement) (hi : ClusterSignStatement) :
    Tendsto traceMaximum atTop (𝓝 1) :=
  traceMaximum_of_limit (coefficient_limit_of_two_statements hk hi)


/-- The proposed cap is eventually exceeded, conditional on both analytic statements. -/
theorem exceeds_one_sub_inv_e
    (hk : RandomContourStatement) (hi : ClusterSignStatement) :
    ∀ᶠ n in atTop, 1 - 1 / Real.exp 1 < traceMaximum n :=
  (trace_limit_of_two_statements hk hi).eventually_const_lt
    (sub_lt_self _ (one_div_pos.mpr (Real.exp_pos _)))

/-- Restrict to positive degrees when taking the supremum. -/
def degreeMaxima : Set ℝ := Set.range (fun n : ℕ => traceMaximum (n+1))

theorem one_not_attained : (1 : ℝ) ∉ degreeMaxima := by
  rintro ⟨n,h⟩
  exact (traceMaximum_sandwich (Nat.succ_pos n)).2.2.ne h

theorem supremum_one_of_two_statements
    (hk : RandomContourStatement) (hi : ClusterSignStatement) :
    IsLUB degreeMaxima 1 ∧ sSup degreeMaxima = 1 := by
  have h : IsLUB degreeMaxima 1 := by
    constructor
    · rintro _ ⟨n,rfl⟩
      exact (traceMaximum_sandwich (Nat.succ_pos n)).2.2.le
    · intro b hb
      apply le_of_tendsto ((trace_limit_of_two_statements hk hi).comp (tendsto_add_atTop_nat 1))
      exact Eventually.of_forall fun n => hb (show traceMaximum (n+1) ∈ degreeMaxima from ⟨n,rfl⟩)
  exact ⟨h,h.csSup_eq (Set.range_nonempty _)⟩

end Hopkins
