import OddEstimate
namespace OddEstimate
open Finset OddLayers
set_option maxHeartbeats 1000000

theorem count (j : ℕ) (hj : 0 < j) (D : Finset ℕ)
    (dvd : ∀ d ∈ D, 3 ≤ d ∧ d ∣ j) : 3*D.card ≤ j := by
  have inj : Set.InjOn (fun d : ℕ => j/d) (D : Set ℕ) := by
    intro a ha b hb h
    obtain ⟨h3,da⟩ := dvd a ha
    obtain ⟨_,db⟩ := dvd b hb
    have eq := Nat.mul_div_cancel' db
    change j/a = j/b at h
    rw [←h] at eq
    apply Nat.mul_right_cancel _ ((Nat.mul_div_cancel' da).trans eq.symm)
    exact Nat.div_pos (Nat.le_of_dvd hj da) (by omega)
  have h := card_le_card_of_injOn (s:=D) (t:=range (j/3+1) \ {0}) (fun d => j/d) (by
    intro d hd
    obtain ⟨h3,hj'⟩ := dvd d hd
    have m := Nat.div_le_div_left h3 (by decide : 0<3) (a:=j)
    have p := Nat.div_pos (Nat.le_of_dvd hj hj') (show 0<d by omega)
    simp only [mem_sdiff,mem_range,mem_singleton]
    omega) inj
  rw [card_sdiff (by simp),card_range,card_singleton] at h
  omega

theorem divisorDiscrepancy (r i j : ℕ) (ht : 2*i+3 ≤ r)
    (hj : 0 < j) (hij : j ≤ i) (D : Finset ℕ)
    (dvd : ∀ d ∈ D, 3 ≤ d ∧ d ∣ j)
    (sign : ℕ → ℤ) (hs : ∀ d ∈ D, |sign d| ≤ 1) :
    3 * |Exterior.colourNumerator r j D sign - (r.choose j:ℤ)| ≤ (j:ℤ)*M r i := by
  unfold Exterior.colourNumerator
  rw [add_sub_cancel_left]
  have h : |∑ d ∈ D, sign d * ((r/d).choose (j/d):ℤ)| ≤ (D.card:ℤ)*M r i := by
    calc
      _ ≤ ∑ d ∈ D, |sign d * ((r/d).choose (j/d) : ℤ)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ D, (M r i : ℤ) := by
        apply sum_le_sum
        intro d hd
        obtain ⟨h3,_⟩ := dvd d hd
        have h₁ : r/d ≤ r/3 := Nat.div_le_div_left h3 (by decide)
        have h₂ : j/d ≤ i/3 := by
          have := Nat.div_le_div_left h3 (by decide : 0<3) (a:=j)
          omega
        have cmp : (r/d).choose (j/d) ≤ M r i :=
          (Nat.choose_le_choose (j/d) h₁).trans (chooseLow (r/3) _ _ h₂ (by omega))
        have v := Int.ofNat_nonneg ((r/d).choose (j/d))
        refine le_trans ?_ (Int.ofNat_le.mpr cmp)
        obtain ⟨u,w⟩ := abs_le.mp (hs d hd)
        apply abs_le.mpr
        exact ⟨by simpa using mul_le_mul_of_nonneg_right u v,
          by simpa using mul_le_mul_of_nonneg_right w v⟩
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  have hc : 3*(D.card:ℤ) ≤ j := by exact_mod_cast count j hj D dvd
  have hm := mul_le_mul_of_nonneg_right hc (Int.ofNat_nonneg (M r i))
  linarith only [hm,h]

/-- The hypothesis here expresses the odd-cycle Möbius formula for the positive
degrees of the raw polynomial. The signs need only have magnitude at most one. -/
def Numerator (r : ℕ) (a : ℕ → ℤ) (i : ℕ) : Prop :=
  ∀ j < i, ∃ D : Finset ℕ, ∃ sign : ℕ → ℤ,
    (∀ d ∈ D, 3 ≤ d ∧ d ∣ j+1) ∧
    (∀ d ∈ D, |sign d| ≤ 1) ∧
    (r:ℤ)*(a (j+1)+a j) = Exterior.colourNumerator r (j+1) D sign

def ref (r j : ℕ) : ℤ := (r-1).choose j
def main (r : ℕ) : ℕ → ℤ
  | 0 => 1
  | j+1 => ((r-2).choose (j+1) : ℤ) - (r-2).choose j

theorem rawRef (r j : ℕ) (hr : 2 ≤ r) :
    ref r (j+1)+ref r j = (r.choose (j+1):ℤ) := by
  unfold ref
  have t := Nat.choose_succ_succ (r-1) j
  rw [show (r-1).succ = r by omega] at t
  simp only [Nat.succ_eq_add_one] at t
  omega

theorem recRef (r j : ℕ) (hr : 2 ≤ r) :
    ref r (j+1)-ref r j = main r (j+1)+main r j := by
  unfold ref
  have t := Nat.choose_succ_succ (r-2) j
  rw [show (r-2).succ = r-1 by omega] at t
  cases j with
  | zero => simp [main] at *; omega
  | succ j =>
    have u := Nat.choose_succ_succ (r-2) j
    rw [show (r-2).succ = r-1 by omega] at u
    rw [main,main]
    simp only [Nat.succ_eq_add_one] at *
    omega

theorem refMargin (r i : ℕ) (hl : 1 ≤ i) (ht : 2*i+3 ≤ r) :
    2*((r-2).choose i:ℤ) ≤ ((i:ℤ)+2)*main r i := by
  cases i with
  | zero => omega
  | succ j =>
    have p : j+1+2 ≤ r-2-j := by omega
    have prod := Nat.mul_le_mul_left ((r-2).choose j) p
    rw [←Nat.choose_succ_right_eq] at prod
    have cast : ((r-2).choose j:ℤ) * ((j:ℤ)+1+2) ≤ ((r-2).choose (j+1):ℤ) * (j+1) := by
      exact_mod_cast prod
    rw [main,Nat.cast_succ]
    linarith only [cast]

theorem mainAbove (r i : ℕ) (hr : 17 ≤ r) (hl : 1 ≤ i) (ht : 2*i+3 ≤ r) :
    (2*(i:ℤ)+1)*(18+i*(i+1)*(M r i:ℤ)) < 18*main r i := by
  have h : ((i:ℤ)+2)*(2*i+1)*(18+i*(i+1)*(M r i:ℤ)) < 36*((r-2).choose i:ℤ) := by
    exact_mod_cast budgetFinal r i hr hl ht
  have m := refMargin r i hl ht
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (i:ℤ)+2 by omega)
  linarith only [h,m]

#print axioms divisorDiscrepancy
#print axioms mainAbove
end OddEstimate

namespace OddEstimate
open OddLayers
set_option maxHeartbeats 1000000

theorem hookError (r i : ℕ) (hr : 17 ≤ r) (ht : 2*i+3 ≤ r)
    (a : ℕ → ℤ) (start : a 0 = 0) (formula : Numerator r a i)
    (j : ℕ) (hj : j ≤ i) :
    6 * |(r:ℤ)*a j-ref r j| ≤ 6+(j:ℤ)*(j+1)*M r i := by
  induction j with
  | zero => simp [start,ref]; decide
  | succ j ih =>
    obtain ⟨D,sign,dvd,hs,f⟩ := formula j hj
    have d := divisorDiscrepancy r i (j+1) ht (by omega) hj D dvd sign hs
    rw [←f,← rawRef r j (by omega)] at d
    let x := (r:ℤ)*(a (j+1)+a j) - (ref r (j+1)+ref r j)
    let y := (r:ℤ)*a j-ref r j
    have z : |(r:ℤ)*a (j+1)-ref r (j+1)| ≤ |x|+|y| := by
      rw [show (r:ℤ)*a (j+1)-ref r (j+1) = x-y by unfold x y;ring]
      apply abs_sub
    unfold x y at z
    rw [Nat.cast_add,Nat.cast_one]
    rw [Nat.cast_add,Nat.cast_one] at d
    linarith only [d,z,ih (by omega)]

theorem weightsError (r i : ℕ) (hr : 17 ≤ r) (ht : 2*i+3 ≤ r)
    (a : ℕ → ℤ) (start : a 0 = 0) (formula : Numerator r a i)
    (j : ℕ) (hj : j ≤ i) :
    18 * |(r:ℤ)*weights a j-main r j| ≤
      (2*(j:ℤ)+1)*(18+(j:ℤ)*(j+1)*M r i) := by
  induction j with
  | zero => simp [weights,main]; decide
  | succ j ih =>
    have h₁ := hookError r i hr ht a start formula (j+1) hj
    have h₂ := hookError r i hr ht a start formula j (by omega)
    let x := (r:ℤ)*a (j+1)-ref r (j+1)
    let y := (r:ℤ)*a j-ref r j
    let z := (r:ℤ)*weights a j-main r j
    have t : |(r:ℤ)*weights a (j+1)-main r (j+1)| ≤ |x|+|y|+|z| := by
      have q : (r:ℤ)*weights a (j+1)-main r (j+1) = x-y-z := by
        unfold x y z
        rw [weights]
        linarith only [recRef r j (by omega)]
      rw [q]
      exact (abs_sub _ _).trans (add_le_add_right (abs_sub x y) _)
    unfold x y z at t
    simp only [Nat.succ_eq_add_one,Nat.cast_add,Nat.cast_one] at h₁ ⊢
    linarith only [h₁,h₂,t,ih (by omega)]

/-- Strict paired-layer positivity for every eligible index of every odd
length ≥ 17. No sign information on Möbius coefficients beyond |μ|≤1 is needed. -/
theorem weightPositive (r i : ℕ) (hr : 17 ≤ r) (hi : 1 ≤ i) (ht : 2*i+3 ≤ r)
    (a : ℕ → ℤ) (start : a 0 = 0) (formula : Numerator r a i) :
    1 ≤ weights a i := by
  have d := weightsError r i hr ht a start formula i le_rfl
  have m := mainAbove r i hr hi ht
  have p : 0 < (r:ℤ)*weights a i := by
    linarith only [d,m,neg_le_abs ((r:ℤ)*weights a i-main r i)]
  have := pos_of_mul_pos_right p (Int.ofNat_nonneg _)
  omega

theorem fromFormula (k : ℕ) (hk : 8 ≤ k) (a f : ℕ → ℤ)
    (start : a 0 = 0)
    (sym : ∀ j, j ≤ 2*k → a (2*k-j) = a j)
    (outside : ∀ j, 2*k < j → a j = 0)
    (raw : ∀ j, j ≤ 2*k → f (j+1) = a (j+1) + a j)
    (formula : Numerator (2*k+1) a k)
    (slope : -1 ≤ derivAtMinusOne (2*k+1) f ∧ derivAtMinusOne (2*k+1) f ≤ 1) :
    Bag k a ∨ ∃ (v : ℕ → ℤ) (l : ℕ), Bag k v ∧
      (evenDeg l = k ∨ evenDeg l = k+1) ∧ a = fun j => v j + seg l l j := by
  apply fromDerivative k (by omega) a f start sym outside raw _ slope
  intro i lo hi
  apply weightPositive (2*k+1) i (by omega) lo (by omega) a start
  exact fun j hj => formula j (by omega)

#print axioms hookError
#print axioms weightsError
#print axioms weightPositive
#print axioms fromFormula
end OddEstimate
