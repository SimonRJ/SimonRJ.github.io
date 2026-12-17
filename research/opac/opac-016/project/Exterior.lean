import Mathlib.Data.Nat.Choose.Vandermonde
import Fourier

namespace Exterior
open Finset

theorem chooseFloor (n j : ℕ) (hj : 0 < j) (ht : j < n) :
    n ≤ n.choose j := by
  have low : ∀ l : ℕ, 1 ≤ l → l ≤ n / 2 → n ≤ n.choose l := by
    intro l e
    induction l, e using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      intro k
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  by_cases h : j ≤ n / 2
  · exact low j hj h
  rw [← Nat.choose_symm (Nat.le_of_lt ht)]
  exact low (n-j) (by omega) (by omega)

/-- Divisor contribution in the Möbius formula, with r=d*t and j=d*l. -/
theorem contribution (r j d t l : ℕ) (hd : 2 ≤ d) (hr : r = d*t)
    (hj : j = d*l) (hp : 0 < j) (hi : j < r) :
    r * t.choose l ≤ 2 * r.choose j := by
  have a : l < t := by
    by_contra! h
    have := Nat.mul_le_mul_left d h
    omega
  have b : 0 < l := by
    by_contra! h
    have z : l = 0 := by omega
    simp [z] at hj
    omega
  have c : 2*t ≤ r := hr.symm ▸ Nat.mul_le_mul_right t hd
  have f : 2*l ≤ j := hj.symm ▸ Nat.mul_le_mul_right l hd
  have g : j-l < r-t := by
    have y := Nat.mul_le_mul_right (t-l) hd
    rw [Nat.mul_sub,Nat.mul_sub,←hr,←hj] at y
    omega
  have main : t.choose l * (r-t).choose (j-l) ≤ r.choose j := by
    conv => rhs; rw [←Nat.add_sub_of_le (show t ≤ r by omega), Nat.add_choose_eq]
    exact single_le_sum (f := fun ij : ℕ × ℕ => t.choose ij.1 * (r-t).choose ij.2)
      (fun i _ => Nat.zero_le _) (show (l,j-l) ∈ antidiagonal j by
        rw [mem_antidiagonal]; simp; omega)
  have z := chooseFloor (r-t) (j-l) (by omega) g
  have zz : r ≤ 2 * (r-t).choose (j-l) := by omega
  calc
    _ ≤ (2 * (r-t).choose (j-l)) * t.choose l := Nat.mul_le_mul_right _ zz
    _ = 2 * (t.choose l * (r-t).choose (j-l)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 2 main

/-- Uniform bound for all nonidentity divisors, with no primality assumption. -/
theorem absoluteSum (r j : ℕ) (hp : 0 < j) (hi : j < r)
    (D : Finset ℕ) (divides : ∀ d ∈ D, 2 ≤ d ∧ d ∣ r ∧ d ∣ j) :
    (∑ d ∈ D, (r/d).choose (j/d)) ≤ r.choose j := by
  let l := min j (r-j)
  have sub : D ⊆ range (l+1) \ {0} := by
    intro d h
    obtain ⟨hd,dr,dj⟩ := divides d h
    have dj' := Nat.le_of_dvd hp dj
    have dr' := Nat.le_of_dvd (show 0 < r-j by omega) (Nat.dvd_sub dr dj)
    simp only [mem_sdiff, mem_range, mem_singleton, l]
    omega
  have card : 2*D.card ≤ r := by
    have a := card_le_card sub
    rw [card_sdiff (by simp), card_range, card_singleton] at a
    unfold l at a
    omega
  have h : r * (∑ d ∈ D, (r/d).choose (j/d)) ≤ r * r.choose j := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _d ∈ D, 2*r.choose j := by
        apply sum_le_sum
        intro d hd
        obtain ⟨a,b,c⟩ := divides d hd
        exact contribution r j d _ _ a (Nat.mul_div_cancel' b).symm
          (Nat.mul_div_cancel' c).symm hp hi
      _ = 2*D.card * r.choose j := by rw [sum_const, smul_eq_mul]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ card
  exact Nat.le_of_mul_le_mul_left h (by omega)

theorem margin {α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    (l m r L R c ref small tail scale : α)
    (prod : L*R = l*r) (hl : 0 ≤ L) (hr : 0 ≤ R) (hc : 0 ≤ c)
    (id : ref+small+tail = c*(2*m-L-R)) (pos : 0 < scale)
    (base : 35*scale ≤ 100*ref) (lo : -(252*scale) ≤ 1000*small)
    (hi : -(2*scale) ≤ 100*tail) : l*r < m*m := by
  apply Fourier.tilted l m r L R c prod hl hr hc
  linarith only [id,pos,base,lo,hi]

#print axioms chooseFloor
#print axioms contribution
#print axioms absoluteSum
#print axioms margin
end Exterior

namespace Exterior
open Finset

/-- The signed numerator of the colour count, without choosing the signs. -/
def colourNumerator (r j : ℕ) (D : Finset ℕ) (sign : ℕ → ℤ) : ℤ :=
  (r.choose j : ℤ) + ∑ d ∈ D, sign d * ((r/d).choose (j/d) : ℤ)

theorem colourBounds (r j : ℕ) (hp : 0 < j) (hi : j < r)
    (D : Finset ℕ) (divides : ∀ d ∈ D, 2 ≤ d ∧ d ∣ r ∧ d ∣ j)
    (sign : ℕ → ℤ) (hs : ∀ d ∈ D, |sign d| ≤ 1) :
    0 ≤ colourNumerator r j D sign ∧ colourNumerator r j D sign ≤ 2 * (r.choose j : ℤ) := by
  have h : |∑ d ∈ D, sign d * ((r/d).choose (j/d) : ℤ)| ≤ (r.choose j : ℤ) := by
    calc
      _ ≤ ∑ d ∈ D, |sign d * ((r/d).choose (j/d) : ℤ)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ D, ((r/d).choose (j/d) : ℤ) := by
        apply sum_le_sum
        intro d hd
        have v := Int.ofNat_nonneg ((r/d).choose (j/d))
        obtain ⟨u,w⟩ := abs_le.mp (hs d hd)
        apply abs_le.mpr
        exact ⟨by simpa using mul_le_mul_of_nonneg_right u v,
          by simpa using mul_le_mul_of_nonneg_right w v⟩
      _ ≤ _ := by exact_mod_cast absoluteSum r j hp hi D divides
  unfold colourNumerator
  obtain ⟨a,b⟩ := abs_le.mp h
  omega

#print axioms colourBounds
end Exterior
