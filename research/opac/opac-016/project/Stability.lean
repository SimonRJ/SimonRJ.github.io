import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Basic

/-! Exact agreement between the unrestricted and slot-limited initial rows.
The cost lists may come from any finite family indexed separately at each cost.
Every positive-cost selection can use at most a labels of cost one. -/
namespace OddStable
open Finset

def unitCount : List ℕ → ℕ
  | [] => 0
  | x :: xs => (if x = 1 then 1 else 0) + unitCount xs

theorem countBound (xs : List ℕ) (hp : ∀ x ∈ xs, 0 < x) :
    xs.length ≤ xs.sum ∧ 2 * xs.length ≤ xs.sum + unitCount xs := by
  induction xs with
  | nil => simp [unitCount]
  | cons x xs ih =>
    obtain ⟨h,k⟩ := ih (fun a ha => hp a (by simp [ha]))
    have hx := hp x (by simp)
    simp only [List.length_cons, List.sum_cons, unitCount]
    split <;> omega

theorem fits {s a : ℕ} (xs : List ℕ) (hp : ∀ x ∈ xs, 0 < x)
    (single : unitCount xs ≤ a) (cost : xs.sum ≤ max s (2*s+1-a)) :
    xs.length ≤ s := by
  obtain ⟨h,k⟩ := countBound xs hp
  omega

abbrev Row := ℕ → ℤ

def divideB (f : Row) : Row
  | 0 => f 0
  | j+1 => f (j+1) - divideB f j

theorem agreePrefix (f g : Row) (k : ℕ) (h : ∀ j ≤ k, f j = g j) :
    divideB f k = divideB g k := by
  induction k with
  | zero => simpa [divideB] using h 0 le_rfl
  | succ k ih =>
    rw [divideB,divideB,h _ le_rfl,ih (fun j hj => h j (by omega))]

variable {α : Type*}

def full (objects : ℕ → Finset α) : Row := fun i => (objects i).card

def restricted (objects : ℕ → Finset α) (costs : α → List ℕ) (s : ℕ) : Row :=
  fun i => ((objects i).filter (fun x => (costs x).length ≤ s)).card

def valid (objects : ℕ → Finset α) (costs : α → List ℕ) (a : ℕ) : Prop :=
  ∀ i, ∀ x ∈ objects i, (costs x).sum = i ∧
    (∀ h ∈ costs x, 0 < h) ∧ unitCount (costs x) ≤ a

theorem stability (objects : ℕ → Finset α) (costs : α → List ℕ) (a s i : ℕ)
    (h : valid objects costs a) (hi : i ≤ max s (2*s+1-a)) :
    divideB (restricted objects costs s) i = divideB (full objects) i := by
  apply agreePrefix
  intro j hj
  unfold restricted full
  rw [filter_true_of_mem]
  intro x hx
  obtain ⟨e,hp,ho⟩ := h j x hx
  exact fits _ hp ho (by omega)

def strictAt (f : Row) (i : ℕ) := f (i-1) * f (i+1) < f i * f i

theorem transfer (objects : ℕ → Finset α) (costs : α → List ℕ) (a s i : ℕ)
    (h : valid objects costs a) (hi : 2 ≤ i) (bound : i ≤ max (s-1) (2*s-a))
    (main : strictAt (divideB (full objects)) i) :
    strictAt (divideB (restricted objects costs s)) i := by
  unfold strictAt
  rw [stability objects costs a s (i-1) h (by omega),
      stability objects costs a s (i+1) h (by omega),
      stability objects costs a s i h (by omega)]
  exact main

#print axioms countBound
#print axioms fits
#print axioms agreePrefix
#print axioms stability
#print axioms transfer
end OddStable
