import LogRatios
import Mathlib.Data.Nat.Choose.Basic

/-!
First logarithmic coefficient for the row with a single-use label of
degree one. Variables a and b count labels in degrees two and three.
-/
namespace LogRatios
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem linear_polynomial (r s : F) (hr : 16 ≤ r) (hs : 33 ≤ s) :
    (3*r+6*s-12)*min r s ≤ 10*(r-3)*(s-1) := by
  rcases le_total r s with h|h
  · rw [min_eq_left h]
    have c : 0 ≤ 4*r-30 := by linarith only [hr]
    rcases le_total r 33 with t|t
    · have h1 := mul_nonneg c (sub_nonneg.mpr hs)
      have h2 := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr t)
      linarith only [h1,h2,t]
    · have h1 := mul_nonneg c (sub_nonneg.mpr h)
      have h2 := mul_nonneg (sub_nonneg.mpr t) (show 0 ≤ r-28 by linarith only [t])
      linarith only [h1,h2,t]
  · rw [min_eq_right h]
    have h1 := mul_nonneg (show 0 ≤ 7*s-10 by linarith only [hs]) (sub_nonneg.mpr h)
    have h2 := mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ s-28 by linarith only [hs])
    linarith only [h1,h2,hs]

theorem linear_raw (r s a b cm c cp B : F) (hr : 16 ≤ r) (hs : 33 ≤ s)
    (apos : 1 ≤ a) (ha : 2*a ≤ r) (hb : r*(r-3) ≤ 6*b)
    (positive : 0 < c)
    (prev : (a+s-2)*cm = (s-1)*c) (next : s*cp = (a+s-1)*c)
    (extract : r*B*c = cp+b*cm-c) :
    min r s ≤ 10*B := by
  have rp : 0 < r := by linarith only [hr]
  have sp : 0 < s := by linarith only [hs]
  have t : 0 < a+s-2 := by linarith only [apos,hs]
  have p : 0 < cm := pos_of_mul_pos_right
    (show 0 < (a+s-2)*cm by rw [prev]; exact mul_pos (by linarith only [hs]) positive) t.le
  have cc : c ≤ cp := by
    apply le_of_mul_le_mul_left _ sp
    rw [next]
    exact mul_le_mul_of_nonneg_right (by linarith only [apos]) positive.le
  have e : (a+s-2)*r*min r s*6 ≤ 10*r*(r-3)*(s-1) := by
    have u : (a+s-2)*6 ≤ 3*r+6*s-12 := by linarith only [ha]
    have v := mul_le_mul_of_nonneg_right u (le_min rp.le sp.le)
    have w := mul_le_mul_of_nonneg_left (v.trans (linear_polynomial r s hr hs)) rp.le
    linarith only [w]
  have u := mul_le_mul_of_nonneg_right e positive.le
  have x := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb p.le) t.le
  have y := mul_le_mul_of_nonneg_left cc t.le
  have z := congrArg (fun i => r*(r-3)*i) prev
  have t' := mul_le_mul_of_nonneg_left extract.ge t.le
  apply le_of_mul_le_mul_left _ (show 0 < (a+s-2)*r*c by exact mul_pos (mul_pos t rp) positive)
  dsimp only at z
  linarith only [u,x,y,z,t']

theorem linear_bound (r s : ℕ) (a b cm c cp B : F) (hr : 16 ≤ r) (hs : 33 ≤ s)
    (apos : 1 ≤ a) (ha : 2*a ≤ r) (hb : (r:F)*((r:F)-3) ≤ 6*b)
    (positive : 0 < c)
    (prev : (a+(s:F)-2)*cm = ((s:F)-1)*c) (next : (s:F)*cp = (a+(s:F)-1)*c)
    (extract : (r:F)*B*c = cp+b*cm-c) :
    (min r s : ℕ) ≤ 10*B := by
  have u := linear_raw (r:F) s a b cm c cp B (by exact_mod_cast hr) (by exact_mod_cast hs)
    apos ha hb positive prev next extract
  simpa only [Nat.cast_min] using u

#print axioms linear_polynomial
#print axioms linear_raw
#print axioms linear_bound
end LogRatios

namespace LogRatios
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem multi_step (a k : ℕ) (ha : 1 ≤ a) (hk : 1 ≤ k) :
    (a+k-1) * Nat.multichoose a (k-1) = k * Nat.multichoose a k := by
  rw [Nat.multichoose_eq, Nat.multichoose_eq]
  have u := Nat.succ_mul_choose_eq (a+(k-1)-1) (k-1)
  rw [show (a+(k-1)-1).succ = a+k-1 by omega, show (k-1).succ = k by omega, mul_comm _ k] at u
  exact u

theorem multi_linear (r s a b : ℕ) (B : F) (hr : 16 ≤ r) (hs : 33 ≤ s)
    (apos : 1 ≤ a) (ha : 2*a ≤ r) (hb : r*(r-3) ≤ 6*b)
    (extract : (r:F)*B*Nat.multichoose a (s-1) =
      (Nat.multichoose a s:F)+b*(Nat.multichoose a (s-2):F)-Nat.multichoose a (s-1)) :
    (min r s : ℕ) ≤ 10*B := by
  apply linear_bound r s (a:F) b (Nat.multichoose a (s-2)) (Nat.multichoose a (s-1))
    (Nat.multichoose a s) B hr hs (by exact_mod_cast apos) (by exact_mod_cast ha) _ _ _ _ extract
  · have q : (r:F)*((r-3 : ℕ):F) ≤ 6*(b:F) := by exact_mod_cast hb
    rw [Nat.cast_sub (by omega : 3 ≤ r)] at q
    simpa using q
  · rw [Nat.multichoose_eq]
    exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  · have u := multi_step a (s-1) apos (by omega)
    rw [show a+(s-1)-1=a+s-2 by omega,show s-1-1=s-2 by omega] at u
    have h : ((a+s-2:ℕ):F)*Nat.multichoose a (s-2) =
        ((s-1:ℕ):F)*Nat.multichoose a (s-1) := by exact_mod_cast u
    rw [Nat.cast_sub (by omega : 2 ≤ a+s),Nat.cast_sub (by omega : 1 ≤ s)] at h
    simpa using h
  · have u := multi_step a s apos (by omega)
    have h : ((a+s-1:ℕ):F)*Nat.multichoose a (s-1) =
        (s:F)*Nat.multichoose a s := by exact_mod_cast u
    rw [Nat.cast_sub (by omega : 1 ≤ a+s)] at h
    simpa using h.symm

theorem lowMinors (r s a b : ℕ) (A B : ℕ → F) (hr : 16 ≤ r) (hs : 33 ≤ s)
    (apos : 1 ≤ a) (ha : 2*a ≤ r) (hb : r*(r-3) ≤ 6*b)
    (start : A 0 = (Nat.multichoose a (s-1):F))
    (entry : (r:F)*A 1 =
      (Nat.multichoose a s:F)+b*(Nat.multichoose a (s-2):F)-Nat.multichoose a (s-1))
    (rec : Recurrence A B (quarterEdge r s))
    (bound : 2 * budget B (quarterEdge r s) (1/4) < B 1) :
    ∀ i, 0 < i → i < quarterEdge r s → A (i-1)*A (i+1) < A i*A i := by
  intro i hi hj
  have h := rec 0 (by omega)
  simp [start] at h
  rw [h, ← mul_assoc] at entry
  have linear := multi_linear r s a b (B 1) hr hs apos ha hb entry
  have p : 0 < A 0 := by
    rw [start, Nat.multichoose_eq]
    exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  exact (quarter_minors A B r s (by omega) (by omega) rec p linear bound).2 i hi hj

#print axioms multi_step
#print axioms multi_linear
#print axioms lowMinors
end LogRatios
