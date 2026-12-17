import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Positivity
namespace Edges
def diff (f : ℕ → ℤ) (n : ℕ) := f (n+1) - f n

def Delta (f : ℕ → ℤ) : ℕ → ℕ → ℤ
 | 0 => f
 | k+1 => Delta (diff f) k

theorem newton (d : ℕ) (f : ℕ → ℤ)
    (stop : ∀ n, Delta f (d+1) n = 0)
    (init : ∀ j ≤ d, 0 ≤ Delta f j 0) : ∀ n, 0 ≤ f n := by
  have step : ∀ n, 0 ≤ diff f n := by
    induction d generalizing f with
    | zero =>
      intro n
      have eq : diff f n = 0 := stop n
      exact le_of_eq eq.symm
    | succ d ih =>
      have h := ih (diff f) stop (fun j hj => init (j+1) (by omega))
      intro n
      induction n with
      | zero => exact init 1 (by omega)
      | succ n hn =>
        have hh := h n
        change 0 ≤ diff f (n+1) - diff f n at hh
        omega
  intro n
  induction n with
  | zero => exact init 0 (by omega)
  | succ n ih =>
    have hh := step n
    unfold diff at hh
    omega

abbrev Row := ℕ → ℕ → ℤ
def det (m : Row) (s i : ℕ) := m s i * m s i - m s (i-1) * m s (i+1)

theorem low (m : Row) (A : ℕ → Fin 13 → ℕ → ℤ)
    (repr : ∀ t k u : ℕ, 4 ≤ t → t ≤ 123 →
      let i := t + 120*k
      33 ≤ (i+21)/2 + u →
      720^2 * det m ((i+21)/2 + u) i =
        ∑ j : Fin 13, A t j k * (u:ℤ)^j.val)
    (deg : ∀ t, 4 ≤ t → t ≤ 123 → ∀ j n, Delta (A t j) (2178-j.val+1) n = 0)
    (sign : ∀ t, 4 ≤ t → t ≤ 123 → ∀ j l, l ≤ 2178-j.val → 0 ≤ Delta (A t j) l 0)
    (s i : ℕ) (hs : 33 ≤ s) (hi : 4 ≤ i) (hu : i + 20 ≤ 2*s) :
    0 ≤ det m s i := by
  let t := 4 + (i-4)%120
  let k := (i-4)/120
  let u := s-(i+21)/2
  have ht : 4 ≤ t := by unfold t; omega
  have hb : t ≤ 123 := by unfold t; omega
  have ei : t + 120*k = i := by unfold t k; omega
  have es : (i+21)/2 + u = s := by unfold u; omega
  have eq := repr t k u ht hb
  dsimp only at eq
  rw [ei, es] at eq
  have h : 0 ≤ 720^2 * det m s i := by
    rw [eq hs]
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (newton _ _ (deg t ht hb j) (sign t ht hb j) k) (by positivity)
  norm_num at h
  omega
#print axioms newton
#print axioms low

theorem remaining (m : Row)
    (finite : ∀ s i, 1 ≤ s → s ≤ 1024 → 1 ≤ i → i+2 ≤ 12*s → 0 ≤ det m s i)
    (first : ∀ s i, 1025 ≤ s → 1 ≤ i → i ≤ 3 → 0 ≤ det m s i)
    (front : ∀ s i, 33 ≤ s → 4 ≤ i → i+20 ≤ 2*s → 0 ≤ det m s i)
    (back : ∀ s i, 1025 ≤ s → 10*s+7 ≤ i → i+2 ≤ 12*s → 0 ≤ det m s i)
    (middle : ∀ s i, 1025 ≤ s → 2*s ≤ i+19 → i ≤ 10*s+6 → 0 ≤ det m s i)
    (s i : ℕ) (hs : 1 ≤ s) (hi : 1 ≤ i) (ht : i+2 ≤ 12*s) :
    0 ≤ det m s i := by
  by_cases a : s ≤ 1024
  · exact finite s i hs a hi ht
  by_cases b : i ≤ 3
  · exact first s i (by omega) hi b
  by_cases c : i+20 ≤ 2*s
  · exact front s i (by omega) (by omega) c
  by_cases e : 10*s+7 ≤ i
  · exact back s i (by omega) e ht
  exact middle s i (by omega) (by omega) (by omega)
#print axioms remaining
end Edges
