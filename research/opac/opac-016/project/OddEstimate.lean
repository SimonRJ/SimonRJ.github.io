import Layers
import Exterior

/-!
Odd single-cycle interval decomposition. The nonidentity divisor terms are
bounded at all coefficients through i by counting the distinct quotients j/d.
-/

namespace OddEstimate
open Finset
set_option maxHeartbeats 1200000

def M (r i : ℕ) := (r/3).choose (i/3)
def cut (i : ℕ) := if i < 3 then 18 else 4
def budget (i : ℕ) := (i+2)*(2*i+1)*(i*(i+1)+cut i)

theorem quartic (b : ℕ) (hb : 7 ≤ b) : (b+1)^4 ≤ 2*b^4 := by
  let t := b-7
  have base : b = t+7 := by unfold t; omega
  rw [base]
  have eq : 2*(t+7)^4 = (t+7+1)^4 +
      (t^4+24*t^3+204*t^2+696*t+706) := by ring
  rw [eq]
  exact Nat.le_add_right _ _

theorem splitMiddle (b : ℕ) (hb : 1 ≤ b) :
    2*(2*b-1).choose b ≤ (2*(b+1)-1).choose (b+1) := by
  have x : (2*b-1).choose (b-1) = (2*b-1).choose b :=
    Nat.choose_symm_of_eq_add (by omega)
  have h := Nat.choose_succ_succ (2*b-1) (b-1)
  rw [show (2*b-1).succ=2*b by omega,show (b-1).succ=b by omega,x] at h
  rw [show 2*(b+1)-1=(2*b).succ by omega,Nat.choose_succ_succ,h]
  omega

theorem middle (b : ℕ) (hb : 7 ≤ b) : 20*b^4 < 36*(2*b-1).choose b := by
  induction b,hb using Nat.le_induction with
  | base => decide +kernel
  | succ b hb ih =>
    have z := Nat.mul_le_mul_left 20 (quartic b hb)
    have y := Nat.mul_le_mul_left 36 (splitMiddle b (by omega))
    omega

theorem bigBudget (i b : ℕ) (hi : 10 ≤ i) (hb : b = i-i/3) :
    budget i ≤ 20*b^4 := by
  have x : i+2 ≤ 2*b := by omega
  have y : 3*(2*i+1) ≤ 10*b := by omega
  have z : i*(i+1)+4 ≤ 3*b^2 := by
    have h := Nat.mul_self_le_mul_self (show 2*i ≤ 3*b by omega)
    have g := Nat.mul_le_mul_left b (show 7 ≤ b by omega)
    nlinarith only [h,g,show 2*i ≤ 3*b by omega,show 7 ≤ b by omega]
  unfold budget cut
  rw [if_neg (by omega : ¬i<3)]
  have t := Nat.mul_le_mul (Nat.mul_le_mul x y) z
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<3)
  linarith only [t]

theorem chooseBudget (r i : ℕ) (hr : 17 ≤ r) (hl : 1 ≤ i) (ht : 2*i+3 ≤ r) :
    budget i < 36*(r-2-r/3).choose (i-i/3) := by
  let n := r-2-r/3
  let b := i-i/3
  change budget i < 36*n.choose b
  by_cases h : 10 ≤ i
  · have u : 7 ≤ b := by unfold b; omega
    have v : 2*b-1 ≤ n := by unfold n b; omega
    exact lt_of_le_of_lt (bigBudget i b h rfl)
      ((middle b u).trans_le (Nat.mul_le_mul_left 36 (Nat.choose_le_choose b v)))
  have bound : ∀ m : ℕ, m ≤ n → budget i < 36*m.choose b → budget i < 36*n.choose b :=
    fun m hmn hb => hb.trans_le (Nat.mul_le_mul_left 36 (Nat.choose_le_choose b hmn))
  unfold b n at *
  have cases : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact bound 10 (by omega) (by decide +kernel)
                  | exact bound 11 (by omega) (by decide +kernel)
                  | exact bound 12 (by omega) (by decide +kernel)

theorem vander (r i : ℕ) (hr : 17 ≤ r) :
    M r i * (r-2-r/3).choose (i-i/3) ≤ (r-2).choose i := by
  unfold M
  conv => rhs; rw [← Nat.add_sub_of_le (show r/3 ≤ r-2 by omega),Nat.add_choose_eq]
  exact single_le_sum (f := fun ij : ℕ × ℕ => (r/3).choose ij.1 * (r-2-r/3).choose ij.2)
    (fun _ _ => Nat.zero_le _) (show (i/3,i-i/3) ∈ antidiagonal i by
      rw [mem_antidiagonal]; simp; omega)

theorem chooseLow (n j k : ℕ) (hj : j ≤ k) (hk : k ≤ n/2) :
    n.choose j ≤ n.choose k := by
  induction k,hj using Nat.le_induction with
  | base => exact le_rfl
  | succ k h ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem massPositive (r i : ℕ) (ht : 2*i+3 ≤ r) :
    0 < M r i := Nat.choose_pos (by omega)

theorem constantCost (r i : ℕ) (hr : 17 ≤ r) (ht : 2*i+3 ≤ r) :
    18 ≤ cut i * M r i := by
  have p := massPositive r i ht
  unfold cut
  split
  · omega
  · have u := Exterior.chooseFloor (r/3) (i/3) (by omega) (by omega)
    unfold M
    omega

theorem budgetFinal (r i : ℕ) (hr : 17 ≤ r) (hl : 1 ≤ i) (ht : 2*i+3 ≤ r) :
    (i+2)*(2*i+1)*(18+i*(i+1)*M r i) < 36*(r-2).choose i := by
  calc
    _ ≤ (i+2)*(2*i+1)*(cut i*M r i+i*(i+1)*M r i) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (constantCost r i hr ht) _)
    _ = M r i * budget i := by unfold budget;ring
    _ < M r i * (36*(r-2-r/3).choose (i-i/3)) :=
      Nat.mul_lt_mul_of_pos_left (chooseBudget r i hr hl ht) (massPositive r i ht)
    _ = 36*(M r i*(r-2-r/3).choose (i-i/3)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 36 (vander r i hr)

#print axioms budgetFinal
end OddEstimate
