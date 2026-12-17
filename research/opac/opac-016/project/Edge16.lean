import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The Bernstein test used for the principal contribution at length sixteen.
   The external derivative and pole enclosures remain hypotheses. -/

namespace Edge16
open Finset
variable {α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]

def transform (c : ℕ → α) (d l : ℕ) : α :=
  ∑ j ∈ range (l+1), c j * ((d-j).choose (l-j) : α)

omit [LinearOrder α] [IsStrictOrderedRing α] in
theorem bernsteinIdentity (c : ℕ → α) (d : ℕ) (x y : α) :
    (∑ j ∈ range (d+1), c j*x^j*(x+y)^(d-j)) =
      ∑ l ∈ range (d+1), transform c d l*x^l*y^(d-l) := by
  let w := fun j l : ℕ => if j ≤ l then
    c j * ((d-j).choose (l-j) : α) * x^l * y^(d-l) else 0
  calc
    _ = ∑ j ∈ range (d+1), ∑ l ∈ range (d+1), w j l := by
      apply sum_congr rfl
      intro j hj
      have h : j ≤ d := Nat.le_of_lt_succ (mem_range.mp hj)
      have z : ∑ l ∈ range j, w j l = 0 := by
        apply sum_eq_zero
        intro l hl
        simp [w,not_le.mpr (mem_range.mp hl)]
      rw [show d+1=j+(d-j+1) by omega, sum_range_add,z,zero_add,add_pow,mul_sum]
      apply sum_congr rfl
      intro n hn
      simp only [w,Nat.le_add_right,if_true,Nat.add_sub_cancel_left,
        Nat.sub_add_eq,pow_add]
      ring
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro l hl
      have h : l ≤ d := Nat.le_of_lt_succ (mem_range.mp hl)
      unfold transform
      rw [← sum_subset (show range (l+1) ⊆ range (d+1) from
        range_mono (by omega)) (f:=fun j => w j l) (by
          intro j _ hj
          simp only [mem_range] at hj
          simp [w,show ¬j ≤ l by omega]),sum_mul,sum_mul]
      apply sum_congr rfl
      intro j hj
      simp [w,Nat.le_of_lt_succ (mem_range.mp hj)]

theorem bernsteinPositive (c : ℕ → α) (d : ℕ) (x : α) (h0 : 0 < x) (h1 : x ≤ 1)
    (pos : ∀ l ≤ d, 0 < transform c d l) :
    0 < ∑ j ∈ range (d+1), c j*x^j := by
  have h := bernsteinIdentity c d x (1-x)
  rw [show x + (1-x) = 1 by ring] at h
  simp only [one_pow,mul_one] at h
  rw [h]
  have hy : 0 ≤ 1-x := sub_nonneg.mpr h1
  apply sum_pos'
  · intro i hi
    exact mul_nonneg (mul_nonneg (pos i (Nat.le_of_lt_succ (mem_range.mp hi))).le
      (pow_nonneg h0.le _)) (pow_nonneg hy _)
  refine ⟨d,mem_range.mpr (by omega),?_⟩
  rw [Nat.sub_self,pow_zero,mul_one]
  exact mul_pos (pos d le_rfl) (pow_pos h0 d)

theorem certified (P : ℕ → ℕ → α) (d k : ℕ) (x u : α)
    (hx : 0 < x) (ht : x ≤ 1) (hu : 0 ≤ u)
    (h : ∀ j ≤ k, ∀ l ≤ d, 0 < transform (P j) d l) :
    0 < ∑ j ∈ range (k+1), (∑ i ∈ range (d+1), P j i * x^i) * u^j := by
  apply sum_pos'
  · intro j hj
    exact mul_nonneg (bernsteinPositive _ d _ hx ht (h _ (Nat.le_of_lt_succ
      (mem_range.mp hj)))).le (pow_nonneg hu _)
  refine ⟨0,mem_range.mpr (by omega),?_⟩
  rw [pow_zero,mul_one]
  exact bernsteinPositive _ _ _ hx ht (h _ (Nat.zero_le _))

def Minor (m : ℕ → ℤ) (i : ℕ) : Prop := m (i-1)*m (i+1) < m i*m i

theorem reflect {m : ℕ → ℤ} (D i : ℕ) (lo : 1 ≤ i) (hi : i < D)
    (sym : ∀ j ≤ D, m (D-j) = m j) (h : Minor m (D-i)) : Minor m i := by
  unfold Minor at *
  rw [show D-i-1 = D-(i+1) by omega,show D-i+1 = D-(i-1) by omega,
    sym _ (by omega),sym _ (by omega),sym _ (by omega),mul_comm] at h
  exact h

theorem residual {s i : ℕ} (m : ℕ → ℤ) (hs : 1 ≤ s) (lo : 1 ≤ i) (hi : i ≤ 12*s)
    (sym : ∀ j ≤ 12*s+1, m (12*s+1-j) = m j)
    (small : s ≤ 2048 → ∀ j, 1 ≤ j → j ≤ 12*s → Minor m j)
    (first : 2049 ≤ s → ∀ j, 1 ≤ j → j+23 ≤ 2*s → Minor m j)
    (next : 2049 ≤ s → ∀ j, 2*s ≤ j+22 → j ≤ 3*s → Minor m j)
    (central : ∀ j, 16*s ≤ 2*(2*s-1+j)+s → 2*(2*s-1+j) ≤ 16*s+s → Minor m j)
    (bad : ¬Minor m i) :
    2049 ≤ s ∧ 3*s < min i (12*s+1-i) ∧ min i (12*s+1-i) < 6*s-s/2 := by
  have a : 2049 ≤ s := by
    by_contra! h
    exact bad (small (by omega) _ lo hi)
  have b : ¬Minor m (12*s+1-i) := fun h => bad (reflect _ i lo (by omega) sym h)
  have L : ∀ j, 1 ≤ j → ¬Minor m j → 3*s < j := by
    intro j hj q
    by_contra! h
    by_cases g : j+23 ≤ 2*s
    · exact q (first a j hj g)
    exact q (next a j (by omega) h)
  have c := L i lo bad
  have e := L (12*s+1-i) (by omega) b
  refine ⟨a,by omega,?_⟩
  by_contra! g
  by_cases h : i ≤ 6*s
  · exact b (central _ (by omega) (by omega))
  exact bad (central _ (by omega) (by omega))

#print axioms bernsteinIdentity
#print axioms bernsteinPositive
#print axioms certified
#print axioms reflect
#print axioms residual
end Edge16
