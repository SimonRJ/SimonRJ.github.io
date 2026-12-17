import Plateau
namespace FiveLocal
open Finset OPAC016
set_option maxHeartbeats 1000000

/-- Five-cycle raw row after shifting off its initial zeros, at multiplicity at least two. -/
def kernel (t : ℤ) : ZSeq := fun x =>
  if x < 0 ∨ 2*t+1 < x then 0 else
  if x = 0 then t else if x = 1 then 3*t-1 else
  if x = 2*t then 2 else if x = 2*t+1 then 1 else 4*t+1-2*x

theorem nonneg (t : ℤ) (ht : 2 ≤ t) (x : ℤ) : 0 ≤ kernel t x := by
  unfold kernel; split_ifs <;> omega

theorem tail (t : ℤ) (ht : 2 ≤ t) :
    kernel t (2*t+1)=1 ∧ kernel t (2*t)=2 ∧ kernel t (2*t-1)=3 ∧
    kernel t (2*t-2)=5 ∧ kernel t (2*t-3) ≤ 7 := by
  repeat' apply And.intro
  all_goals unfold kernel; split_ifs <;> omega

theorem early (t x : ℤ) (ht : 2 ≤ t) (hx : x < 2*t-2) :
    2*kernel t x ≤ 3*kernel t (x+1) := by
  unfold kernel; split_ifs <;> omega

theorem inward (t x y : ℤ) (ht : 2 ≤ t) (lo : 0 ≤ x) (hi : y ≤ 2*t+1)
    (space : x+2 ≤ y) (except : x ≠ 2*t-2 ∨ y ≠ 2*t) :
    kernel t x * kernel t y ≤ kernel t (x+1) * kernel t (y-1) := by
  by_cases a : x = 0
  · have u : kernel t y ≤ 2*kernel t (y-1) := by unfold kernel; split_ifs <;> omega
    have v : 2*kernel t x ≤ kernel t (x+1) := by unfold kernel; split_ifs <;> omega
    have b := mul_le_mul_of_nonneg_left u (nonneg t ht x)
    have c := mul_le_mul_of_nonneg_right v (nonneg t ht (y-1))
    linarith only [b,c]
  by_cases b : x = 1
  · have u : kernel t y ≤ kernel t (y-1) := by unfold kernel; split_ifs <;> omega
    have v : kernel t x ≤ kernel t (x+1) := by unfold kernel; split_ifs <;> omega
    exact mul_le_mul v u (nonneg _ ht _) (nonneg _ ht _)
  by_cases c : y = 2*t+1
  · have u : kernel t x ≤ 2*kernel t (x+1) := by unfold kernel; split_ifs <;> omega
    rw [c, show 2*t+1-1=2*t by omega,(tail t ht).1,(tail t ht).2.1]
    omega
  by_cases d : y = 2*t
  · rw [d,(tail t ht).2.1,(tail t ht).2.2.1]
    have e := early t x ht (by omega)
    omega
  have eq : ∀ z, 2 ≤ z → z < 2*t → kernel t z = 4*t+1-2*z := by
    intro z l h; unfold kernel; split_ifs <;> omega
  rw [eq x (by omega) (by omega),eq y (by omega) (by omega),
      eq (x+1) (by omega) (by omega),eq (y-1) (by omega) (by omega)]
  linarith only [space]

theorem contract (t : ℤ) (ht : 2 ≤ t) (k : ℕ) (x y : ℤ) (lo : 0 ≤ x)
    (hi : y ≤ 2*t+1) (order : x+k ≤ y-k)
    (bad : kernel t (x+k)*kernel t (y-k) < kernel t x * kernel t y) :
    x = 2*t-2 ∧ y = 2*t := by
  induction k generalizing x y with
  | zero => simp at bad
  | succ k ih =>
    by_contra! no
    have a := inward t x y ht lo hi (by omega) (by omega)
    have e := ih (x+1) (y-1) (by omega) (by omega) (by omega)
      (by rw [show x+1+k=x+(k+1:ℕ) by omega, show y-1-k=y-(k+1:ℕ) by omega]
          exact bad.trans_le a)
    have kp : 1 ≤ k := by
      by_contra! u
      have v : k = 0 := by omega
      subst k
      simp only [Nat.cast_succ,Nat.cast_zero,zero_add] at bad
      exact (not_lt_of_ge a) bad
    have h := tail t ht
    have f : x=2*t-3 := by omega
    have g : y=2*t+1 := by omega
    have c : x+(k+1:ℕ)=2*t-1 := by omega
    have d : y-(k+1:ℕ)=2*t-1 := by omega
    rw [c,d,f,g,h.2.2.1,h.1] at bad
    omega

theorem onlyValley (t i j a b : ℤ) (ht : 2 ≤ t) (hi : i < j) (ha : a < b)
    (bad : kernel t (i-a)*kernel t (j-b) < kernel t (i-b)*kernel t (j-a)) :
    b=a+1 ∧ i=a+(2*t-1) ∧ j=a+2*t := by
  have z := mul_nonneg (nonneg t ht (i-a)) (nonneg t ht (j-b))
  have lo : 0 ≤ i-b := by
    by_contra! c
    rw [show kernel t (i-b)=0 by unfold kernel; rw [if_pos (by omega)],zero_mul] at bad
    omega
  have up : j-a ≤ 2*t+1 := by
    by_contra! c
    rw [show kernel t (j-a)=0 by unfold kernel; rw [if_pos (by omega)],mul_zero] at bad
    omega
  by_cases h : i-a ≤ j-b
  · have v := contract t ht (b-a).toNat (i-b) (j-a) lo up (by omega)
      (by rwa [show i-b+((b-a).toNat : ℤ)=i-a by omega,
               show j-a-((b-a).toNat : ℤ)=j-b by omega])
    omega
  have v := contract t ht (j-i).toNat (i-b) (j-a) lo up (by omega)
    (by rwa [show i-b+((j-i).toNat : ℤ)=j-b by omega,
             show j-a-((j-i).toNat : ℤ)=i-a by omega, mul_comm (kernel t (j-b))])
  omega

theorem peakBound (P L K J : ℤ) (pos : 0 < P) (left : L ≤ P) (near : P ≤ 2*L)
    (hK : 0 ≤ K) (desc : K ≤ L) (one : P*K ≤ L*L) (two : L*J ≤ K*K) :
    2*P-L-K ≤ 3*(L+K-2*J) := by
  have lj : P*J ≤ L*K := by
    apply le_of_mul_le_mul_left _ (show 0 < L by omega)
    have b := mul_le_mul_of_nonneg_right one hK
    have c := mul_le_mul_of_nonneg_left two pos.le
    linarith only [b,c]
  apply le_of_mul_le_mul_left _ pos
  by_cases h : 6*L ≤ 4*P
  · have a := mul_nonneg (show 0 ≤ 4*P-6*L by omega) hK
    have b := mul_le_mul_of_nonneg_left near pos.le
    linarith only [a,b,lj]
  have a := mul_nonneg (show 0 ≤ 6*L-4*P by omega) (show 0 ≤ L-K by omega)
  have b := mul_nonneg (show 0 ≤ P-L by omega) (show 0 ≤ 3*L-P by omega)
  linarith only [a,b,lj]

#print axioms onlyValley
#print axioms peakBound
end FiveLocal

namespace FiveLocal
open Finset OPAC016
set_option maxHeartbeats 1000000

def spot (f : ZSeq) (i k : ℤ) := if i=k then diff f i else 0

theorem weight (S : Finset ℤ) (f : ZSeq) (full : ∀ i, diff f i ≠ 0 → i ∈ S)
   (i : ℤ) : ∑ k ∈ S, spot f i k = diff f i := by
  unfold spot
  by_cases h : diff f i = 0
  · simp [h]
  simp [full i h]

theorem localized (S : Finset ℤ) (f : ZSeq) (full : ∀ i, diff f i ≠ 0 → i ∈ S)
    (t p : ℤ) (ht : 2 ≤ t)
    (after : ∀ k, p < k → diff f k ≤ 0) :
    conv S (kernel t) (diff f) (p+2*t) ≤
        2*diff f p + diff f (p-1) + 3*diff f (p+1) ∧
    3*conv S (kernel t) (diff f) (p+2*t) - 2*conv S (kernel t) (diff f) (p+(2*t-1)) ≤
        -diff f (p-1) - 2*diff f (p-2) - diff f (p+1) := by
  have h := tail t ht
  have zero : ∀ k : ℤ, 2*t+1 < k → kernel t k = 0 := by
    intro k hk
    unfold kernel
    rw [if_pos (by omega)]
  constructor
  · rw [←weight S f full p,←weight S f full (p-1),←weight S f full (p+1)]
    unfold conv
    rw [mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
    apply sum_le_sum
    intro k _
    unfold spot
    by_cases a : k < p-1
    · rw [zero _ (by omega),zero_mul]
      split_ifs <;> omega
    by_cases b : k > p+1
    · have c := mul_nonpos_of_nonneg_of_nonpos (nonneg t ht (p+2*t-k)) (after k (by omega))
      split_ifs <;> omega
    rcases show k=p-1 ∨ k=p ∨ k=p+1 by omega with u|u|u <;> subst k
    · rw [show p+2*t-(p-1)=2*t+1 by omega,h.1]
      split_ifs <;> omega
    · rw [show p+2*t-p=2*t by omega,h.2.1]
      split_ifs <;> omega
    · rw [show p+2*t-(p+1)=2*t-1 by omega,h.2.2.1]
      split_ifs <;> omega
  · rw [←weight S f full (p-1),←weight S f full (p-2),←weight S f full (p+1)]
    unfold conv
    rw [mul_sum,mul_sum,mul_sum,←sum_neg_distrib,←sum_sub_distrib,←sum_sub_distrib,←sum_sub_distrib]
    apply sum_le_sum
    intro k _
    unfold spot
    by_cases a : k < p-2
    · rw [zero (p+2*t-k) (by omega),zero (p+(2*t-1)-k) (by omega)]
      split_ifs <;> omega
    by_cases b : k > p+1
    · have x := early t (p+(2*t-1)-k) ht (by omega)
      rw [show p+(2*t-1)-k+1=p+2*t-k by omega] at x
      have c := mul_le_mul_of_nonpos_right x (after k (by omega))
      rw [mul_assoc,mul_assoc] at c
      split_ifs <;> omega
    rcases show k=p-2 ∨ k=p-1 ∨ k=p ∨ k=p+1 by omega with u|u|u|u <;> subst k
    · rw [zero (p+2*t-(p-2)) (by omega),show p+(2*t-1)-(p-2)=2*t+1 by omega,h.1]
      split_ifs <;> omega
    · rw [show p+2*t-(p-1)=2*t+1 by omega,show p+(2*t-1)-(p-1)=2*t by omega,h.1,h.2.1]
      split_ifs <;> omega
    · rw [show p+2*t-p=2*t by omega,show p+(2*t-1)-p=2*t-1 by omega,h.2.1,h.2.2.1]
      split_ifs <;> omega
    · rw [show p+2*t-(p+1)=2*t-1 by omega,show p+(2*t-1)-(p+1)=2*t-2 by omega,
          h.2.2.1,h.2.2.2.1]
      split_ifs <;> omega

/-- The two local minors and the one-step bound only need to be checked at a strict peak. -/
def PeakTests (f : ZSeq) : Prop :=
    ∀ p, 0 < diff f p → diff f (p+1) < 0 →
       f p ≤ 2*f (p-1) ∧ f p*f (p-2) ≤ f (p-1)*f (p-1) ∧
       f (p-1)*f (p-3) ≤ f (p-2)*f (p-2)

theorem addFives (S : Finset ℤ) (f : ZSeq) (full : ∀ i, diff f i ≠ 0 → i ∈ S)
    (t : ℤ) (ht : 2 ≤ t) (nn : ∀ i, 0 ≤ f i) (turn : Turn (diff f))
    (tests : PeakTests f) : Turn (conv S (kernel t) (diff f)) := by
  intro i j ij fall
  by_contra! rise
  obtain ⟨p,b,ab,hp,hb,hbad⟩ := locate S _ _ (nonneg t ht) turn i j ij fall rise
  obtain ⟨rfl,rfl,rfl⟩ := onlyValley t i j p b ht ij ab hbad
  have after : ∀ k, p < k → diff f k ≤ 0 := by
    intro k hk
    rcases show k=p+1 ∨ p+1<k by omega with e|e
    · rw [e]; exact hb.le
    exact turn _ _ e hb
  have before : 0 ≤ diff f (p-1) := by
    by_contra! z
    exact (not_lt_of_ge (turn (p-1) p (by omega) z)) hp
  obtain ⟨a,c,d⟩ := tests p hp hb
  obtain ⟨g,h⟩ := localized S f full t p ht after
  unfold diff at hp before
  rw [show p-1-1=p-2 by omega] at before
  have q := peakBound (f p) (f (p-1)) (f (p-2)) (f (p-3))
    (by have := nn (p-1); omega) (by omega) a (nn _) (by omega) c d
  have e : 2*diff f p + diff f (p-1) + 3*(-diff f (p-1)-2*diff f (p-2)) ≤ 0 := by
    unfold diff
    rw [show p-1-1=p-2 by omega,show p-2-1=p-3 by omega]
    omega
  omega

#print axioms localized
#print axioms addFives
end FiveLocal
