import Reduction
import Mathlib.Data.Nat.Notation

/-!
# Replacing the final singleton by the two clusters

The base sizes are natural numbers. This module separates the exact tests on
their values from the asymptotic estimates needed to satisfy those tests.
-/

namespace Hopkins

open OPAC038.Reduction

/-- The two parts at the higher ratio and the six at the lower ratio. -/
def tail (t₁ t₂ L : ℕ) : List ℕ :=
  [t₁ + L - 1, t₁, t₂ + L - 3, t₂, t₂, t₂, t₂, t₂]

/-- Total degree contributed by the tail when `3 ≤ L`. -/
def tailDegree (t₁ t₂ L : ℕ) : ℕ :=
  2 * t₁ + 6 * t₂ + 2 * L - 4

/-- Append the two clusters to a core without its singleton. -/
def appended (H : List ℕ) (t₁ t₂ L : ℕ) : List ℕ :=
  H ++ tail t₁ t₂ L

private theorem sum_append_nat (H K : List ℕ) : (H ++ K).sum = H.sum + K.sum := by
  induction H with
  | nil => simp
  | cons a H ih => simp only [List.cons_append, List.sum_cons, ih, Nat.add_assoc]

@[simp] theorem tail_length (t₁ t₂ L : ℕ) : (tail t₁ t₂ L).length = 8 := rfl

@[simp] theorem appended_length (H : List ℕ) (t₁ t₂ L : ℕ) :
    (appended H t₁ t₂ L).length = H.length + 8 := by
  rw [appended, List.length_append, tail_length]

variable {H : List ℕ} {n t₁ t₂ L : ℕ}

theorem tail_sum (t₁ t₂ : ℕ) (hL : 3 ≤ L) :
    (tail t₁ t₂ L).sum = tailDegree t₁ t₂ L := by
  simp only [tail, List.sum_cons, List.sum_nil, tailDegree]
  omega

theorem appended_sum (H : List ℕ) (t₁ t₂ : ℕ) (hL : 3 ≤ L) :
    (appended H t₁ t₂ L).sum = H.sum + tailDegree t₁ t₂ L := by
  rw [appended, sum_append_nat, tail_sum t₁ t₂ hL]

theorem tail_bounds (hL : 3 ≤ L) (hgap : t₂ + L - 3 ≤ t₁) {b : ℕ}
    (hb : b ∈ tail t₁ t₂ L) :
    t₂ ≤ b ∧ b ≤ t₁ + L - 1 := by
  simp [tail] at hb
  omega

theorem tail_valid (hL : 3 ≤ L) (ht : 0 < t₂) (hgap : t₂ + L - 3 ≤ t₁) :
    Valid (tailDegree t₁ t₂ L) (tail t₁ t₂ L) := by
  refine ⟨tail_sum t₁ t₂ hL, ?_, fun b hb => Nat.lt_of_lt_of_le ht (tail_bounds hL hgap hb).1⟩
  simp [tail, List.pairwise_cons, List.forall_mem_cons]
  omega

/-- The height bound permits equality at the junction between the two lists. -/
theorem appended_valid (hL : 3 ≤ L) (ht : 0 < t₂) (hgap : t₂ + L - 3 ≤ t₁)
    (hd : tailDegree t₁ t₂ L ≤ n) (hc : Valid (n - tailDegree t₁ t₂ L) H)
    (hh : ∀ a ∈ H, t₁ + L - 1 ≤ a) :
    Valid n (appended H t₁ t₂ L) := by
  obtain ⟨hs, ho, hp⟩ := hc
  obtain ⟨_, hto, htp⟩ := tail_valid hL ht hgap
  refine ⟨?_, List.pairwise_append.mpr ⟨ho, hto, ?_⟩, ?_⟩
  · rw [appended_sum H t₁ t₂ hL, hs, Nat.sub_add_cancel hd]
  · exact fun a ha b hb => Nat.le_trans (tail_bounds hL hgap hb).2 (hh a ha)
  · intro a ha
    exact (List.mem_append.mp ha).elim (hp a) (htp a)

/-- Start from the old row in degree `n - d + 1` and replace its final singleton. -/
theorem appended_valid_of_singleton (hL : 3 ≤ L) (ht : 0 < t₂)
    (hgap : t₂ + L - 3 ≤ t₁) (hd : tailDegree t₁ t₂ L ≤ n)
    (hc : Valid (n - tailDegree t₁ t₂ L + 1) (H ++ [1]))
    (hh : ∀ a ∈ H, t₁ + L - 1 ≤ a) :
    Valid n (appended H t₁ t₂ L) := by
  obtain ⟨hs, ho, hp⟩ := hc
  rw [sum_append_nat, List.sum_cons, List.sum_nil, Nat.add_zero] at hs
  exact appended_valid hL ht hgap hd
    ⟨Nat.add_right_cancel hs, (List.pairwise_append.mp ho).1,
      fun a ha => hp a (List.mem_append_left [1] ha)⟩ hh

/-- In a weakly decreasing list it suffices to check the last height.
The condition is vacuous for an empty core. -/
private theorem lower_bound_of_last {m : ℕ} (ho : H.Pairwise (· ≥ ·))
    (hh : ∀ a, H.getLast? = some a → m ≤ a) :
    ∀ a ∈ H, m ≤ a := by
  cases he : H.getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff.mp he]
    simp
  | some b =>
    have hb := hh b he
    obtain ⟨K, rfl⟩ := List.getLast?_eq_some_iff.mp he
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact Nat.le_trans hb ((List.pairwise_append.mp ho).2.2 a ha b (by simp))
    · exact (List.mem_singleton.mp ha).symm ▸ hb

/-- Delete the singleton explicitly. The new row has seven more parts than
the old row, and its degree is exactly `n`. -/
theorem replace_singleton {row : List ℕ} (hL : 3 ≤ L) (ht : 0 < t₂)
    (hgap : t₂ + L - 3 ≤ t₁) (hd : tailDegree t₁ t₂ L ≤ n)
    (hc : Valid (n - tailDegree t₁ t₂ L + 1) row) (hlast : row.getLast? = some 1)
    (hh : ∀ a, row.dropLast.getLast? = some a → t₁ + L - 1 ≤ a) :
    Valid n (appended row.dropLast t₁ t₂ L) ∧
    (appended row.dropLast t₁ t₂ L).length = row.length + 7 := by
  obtain ⟨K, rfl⟩ := List.getLast?_eq_some_iff.mp hlast
  have he : (K ++ [1]).dropLast = K := by simp [List.dropLast_append]
  rw [he] at hh ⊢
  refine ⟨appended_valid_of_singleton hL ht hgap hd hc ?_, ?_⟩
  · exact lower_bound_of_last (List.pairwise_append.mp hc.2.1).1 hh
  · rw [appended_length, List.length_append]
    rfl

/-- The degree, ordering and positivity conditions are also necessary. -/
theorem appended_valid_iff (hL : 3 ≤ L) :
    Valid n (appended H t₁ t₂ L) ↔
      0 < t₂ ∧ t₂ + L - 3 ≤ t₁ ∧ tailDegree t₁ t₂ L ≤ n ∧
      Valid (n - tailDegree t₁ t₂ L) H ∧ (∀ a ∈ H, t₁ + L - 1 ≤ a) := by
  constructor
  · rintro ⟨hs, ho, hp⟩
    rw [appended_sum H t₁ t₂ hL] at hs
    obtain ⟨hH, ht, hcross⟩ := List.pairwise_append.mp ho
    refine ⟨hp t₂ (List.mem_append_right H (by simp [tail])), ?_, by omega,
      ⟨by omega, hH, fun a ha => hp a (List.mem_append_left _ ha)⟩,
      fun a ha => hcross a ha _ (by simp [tail])⟩
    exact (List.pairwise_cons.mp (List.pairwise_cons.mp ht).2).1 _ (by simp)
  · rintro ⟨ht, hgap, hd, hc, hh⟩
    exact appended_valid hL ht hgap hd hc hh

end Hopkins
