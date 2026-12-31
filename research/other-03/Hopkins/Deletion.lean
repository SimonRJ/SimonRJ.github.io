import Hopkins.Uniform

/-!
# Joint survival of uniform multiplicities

Deleting `h k` parts of every size `k` gives a bijection from columns
meeting all the thresholds to columns of degree `n - weight n h`.
The count includes any Boolean test on the remaining profile. It also
covers degree zero and the case where deletion leaves the empty partition.
-/

namespace Hopkins

open MeasureTheory OPAC038 OPAC038.Singletons

/-- All requested parts are present. The thresholds are extended by zero. -/
noncomputable def survives (h f : ℕ → ℕ) : Bool := by
  classical
  exact decide (∀ k, h k ≤ f k)

theorem survives_iff (h f : ℕ → ℕ) : survives h f = true ↔ ∀ k, h k ≤ f k := by
  simp only [survives, decide_eq_true_eq]

private theorem weight_add (n : ℕ) (f h : ℕ → ℕ) :
    weight n (f + h) = weight n f + weight n h := by
  simp only [weight, Pi.add_apply, Nat.mul_add, total_add]

private theorem weight_restrict {n m : ℕ} (f : ℕ → ℕ) (hs : ∀ k, m < k → f k = 0)
    (hm : m ≤ n) : weight n f = weight m f := by
  induction n with
  | zero => rw [Nat.eq_zero_of_le_zero hm]
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hm with he | hl
    · rw [he]
    · change weight n f + (n + 1) * f (n + 1) = weight m f
      rw [hs _ hl, Nat.mul_zero, Nat.add_zero, ih (Nat.le_of_lt_succ hl)]

private theorem restore_parts {f h : ℕ → ℕ} (hle : ∀ k, h k ≤ f k) :
    f - h + h = f := funext fun k => Nat.sub_add_cancel (hle k)

private theorem remove_parts (g h : ℕ → ℕ) :
    g + h - h = g := funext fun k => Nat.add_sub_cancel (g k) (h k)

private theorem weight_balance {n : ℕ} {f h : ℕ → ℕ} (hf : Profile n f)
    (hle : ∀ k, h k ≤ f k) : weight n (f - h) + weight n h = n := by
  rw [← weight_add, restore_parts hle, hf.2.2]

/-- Any remaining part has size at most the remaining weight. -/
theorem profile_after_deletion {n : ℕ} {f h : ℕ → ℕ} (hf : Profile n f)
    (hle : ∀ k, h k ≤ f k) : Profile (n - weight n h) (f - h) := by
  have hw := (Nat.sub_eq_of_eq_add (weight_balance hf hle).symm).symm
  have hs : ∀ k, n - weight n h < k → (f - h) k = 0 := by
    intro k hk
    by_cases hn : n < k
    · simp only [Pi.sub_apply, hf.2.1 k hn, Nat.zero_sub]
    · apply Nat.eq_zero_of_not_pos
      intro hp
      have hbound : k * (f - h) k ≤ weight n (f - h) :=
        total_ge n (fun i => i * (f - h) i) k (by omega) (by omega)
      exact (not_le_of_gt hk) ((Nat.le_mul_of_pos_right k hp).trans (hbound.trans_eq hw))
  exact ⟨by simp only [Pi.sub_apply, hf.1, Nat.zero_sub], hs,
    (weight_restrict (f - h) hs (Nat.sub_le n _)).symm.trans hw⟩

theorem profile_after_insertion {n : ℕ} {g h : ℕ → ℕ}
    (h0 : h 0 = 0) (hs : ∀ k, n < k → h k = 0) (hw : weight n h ≤ n)
    (hg : Profile (n - weight n h) g) : Profile n (g + h) := by
  refine ⟨by rw [Pi.add_apply, hg.1, h0, Nat.add_zero], ?_, ?_⟩
  · intro k hk
    rw [Pi.add_apply, hg.2.1 k ((Nat.sub_le n _).trans_lt hk), hs k hk, Nat.add_zero]
  · rw [weight_add, weight_restrict g hg.2.1 (Nat.sub_le n _), hg.2.2, Nat.sub_add_cancel hw]

/-- Count a selection on the reduced profiles by inserting all the deleted parts. -/
theorem deletion_count (n : ℕ) (h : ℕ → ℕ) (h0 : h 0 = 0)
    (hs : ∀ k, n < k → h k = 0) (hw : weight n h ≤ n) (b : (ℕ → ℕ) → Bool) :
    ((columns n).filter (fun f => survives h f && b (f - h))).length =
      ((columns (n - weight n h)).filter b).length := by
  let ys := (columns (n - weight n h)).filter b
  have nd : (ys.map (· + h)).Nodup := by
    apply mapND _ _ ((columns_nd _).filter b)
    intro x _ y _ he
    simpa only [remove_parts] using congrArg (· - h) he
  rw [← List.length_map (as := ys) (· + h)]
  apply sameLength _ _ ((columns_nd n).filter _) nd
  intro f
  simp only [ys, List.mem_filter, mem_columns, Bool.and_eq_true, survives_iff, List.mem_map]
  constructor
  · rintro ⟨hf, hle, hb⟩
    exact ⟨f - h, ⟨profile_after_deletion hf hle, hb⟩, restore_parts hle⟩
  · rintro ⟨g, ⟨hg, hb⟩, rfl⟩
    rw [remove_parts]
    exact ⟨profile_after_insertion h0 hs hw hg, fun k => Nat.le_add_left _ _, hb⟩

theorem survival_count (n : ℕ) (h : ℕ → ℕ) (h0 : h 0 = 0)
    (hs : ∀ k, n < k → h k = 0) (hw : weight n h ≤ n) :
    ((columns n).filter (survives h)).length = p (n - weight n h) := by
  simpa only [Bool.and_true, List.filter_true, p] using
    deletion_count n h h0 hs hw (fun _ => true)

/-- A threshold of excessive weight is impossible, even if the support is unrestricted. -/
theorem survival_count_of_lt (n : ℕ) (h : ℕ → ℕ) (hw : n < weight n h) :
    ((columns n).filter (survives h)).length = 0 := by
  apply List.length_eq_zero_iff.mpr
  apply List.filter_eq_nil_iff.mpr
  intro f hf he
  have hbal := weight_balance ((mem_columns n f).mp hf) ((survives_iff h f).mp he)
  omega

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {Z : Ω → ℕ → ℕ}

theorem uniform_deletion (hu : UniformColumn μ n Z) (h : ℕ → ℕ) (h0 : h 0 = 0)
    (hs : ∀ k, n < k → h k = 0) (hw : weight n h ≤ n) (b : (ℕ → ℕ) → Bool) :
    μ.real {ω | (∀ k, h k ≤ Z ω k) ∧ b (Z ω - h) = true} =
      (((columns (n - weight n h)).filter b).length : ℝ) / (p n : ℝ) := by
  simpa only [Bool.and_eq_true, survives_iff, deletion_count n h h0 hs hw b] using
    uniform_count hu (fun f => survives h f && b (f - h))

theorem uniform_survival (hu : UniformColumn μ n Z) (h : ℕ → ℕ) (h0 : h 0 = 0)
    (hs : ∀ k, n < k → h k = 0) (hw : weight n h ≤ n) :
    μ.real {ω | ∀ k, h k ≤ Z ω k} = (p (n - weight n h) : ℝ) / (p n : ℝ) := by
  simpa only [survives_iff, survival_count n h h0 hs hw] using uniform_count hu (survives h)

theorem uniform_survival_of_lt (hu : UniformColumn μ n Z) (h : ℕ → ℕ)
    (hw : n < weight n h) : μ.real {ω | ∀ k, h k ≤ Z ω k} = 0 := by
  simpa only [survives_iff, survival_count_of_lt n h hw, Nat.cast_zero, zero_div] using
    uniform_count hu (survives h)

/-- Conditional on survival, every Boolean test has its uniform probability
at the smaller degree. This is a ratio of the two event probabilities. -/
theorem uniform_deletion_ratio (hu : UniformColumn μ n Z) (h : ℕ → ℕ) (h0 : h 0 = 0)
    (hs : ∀ k, n < k → h k = 0) (hw : weight n h ≤ n) (b : (ℕ → ℕ) → Bool) :
    μ.real {ω | (∀ k, h k ≤ Z ω k) ∧ b (Z ω - h) = true} /
      μ.real {ω | ∀ k, h k ≤ Z ω k} =
      (((columns (n - weight n h)).filter b).length : ℝ) / (p (n - weight n h) : ℝ) := by
  rw [uniform_deletion hu h h0 hs hw, uniform_survival hu h h0 hs hw]
  exact div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr (p_pos n).ne') _ _

end Hopkins
