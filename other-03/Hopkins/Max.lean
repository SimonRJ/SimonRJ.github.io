import Hopkins.Uniform

/-!
# Maximum negative share

For fixed degree the possible numerators lie in a finite interval of natural
numbers. This suffices to show that the supremum over all valid rows is attained.
-/

namespace Hopkins

open Filter Topology OPAC038.Singletons OPAC038.Reduction

/-- Fraction of the columns of degree `n` on which the row is negative. -/
noncomputable def share (n : ℕ) (r : List ℕ) : ℝ :=
  (negCount n r : ℝ) / (p n : ℝ)

/-- Maximum negative fraction over the partitions of degree `n`. -/
noncomputable def maxShare (n : ℕ) : ℝ :=
  sSup {s : ℝ | ∃ r, Valid n r ∧ s = share n r}

theorem negCount_le_p (n : ℕ) (r : List ℕ) : negCount n r ≤ p n :=
  List.length_filter_le _ _

theorem share_le_one (n : ℕ) (r : List ℕ) : share n r ≤ 1 :=
  (div_le_one (Nat.cast_pos.mpr (p_pos n))).mpr (Nat.cast_le.mpr (negCount_le_p n r))

theorem finite_shares (n : ℕ) :
    {s : ℝ | ∃ r, Valid n r ∧ s = share n r}.Finite := by
  refine ((Set.finite_Iic (p n)).image (fun k : ℕ => (k : ℝ) / (p n : ℝ))).subset ?_
  rintro s ⟨r, _, rfl⟩
  exact ⟨negCount n r, negCount_le_p n r, rfl⟩

/-- The empty partition also gives attainment in degree zero. -/
theorem maxShare_attained (n : ℕ) :
    ∃ r, Valid n r ∧ maxShare n = share n r := by
  have hne : {s : ℝ | ∃ r, Valid n r ∧ s = share n r}.Nonempty := by
    cases n with
    | zero => exact ⟨_, [], by simp [Valid], rfl⟩
    | succ n => exact ⟨_, [n+1], by simp [Valid], rfl⟩
  exact hne.csSup_mem (finite_shares n)

theorem share_le_maxShare {n : ℕ} {r : List ℕ} (hr : Valid n r) :
    share n r ≤ maxShare n :=
  le_csSup (finite_shares n).bddAbove ⟨r, hr, rfl⟩

theorem maxShare_le_one (n : ℕ) : maxShare n ≤ 1 := by
  obtain ⟨r, _, hr⟩ := maxShare_attained n
  exact hr.trans_le (share_le_one n r)

/-- Eventual witnesses for every lower threshold below one force convergence
of the maximum, even if the witness depends on both the threshold and degree. -/
theorem maxShare_tendsto
    (h : ∀ b : ℝ, b < 1 → ∀ᶠ n in atTop, ∃ r, Valid n r ∧ b < share n r) :
    Tendsto maxShare atTop (𝓝 1) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro b hb
    filter_upwards [h b hb] with n hn
    obtain ⟨r, hr, hbr⟩ := hn
    exact hbr.trans_le (share_le_maxShare hr)
  · intro b hb
    exact Eventually.of_forall fun n => (maxShare_le_one n).trans_lt hb

end Hopkins
