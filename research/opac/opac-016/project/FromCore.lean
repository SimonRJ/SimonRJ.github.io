import Descending

/-! Core, Section 6. A unimodal row with midpoint concavity near its peak
can be used in both the five-block and the odd-product arguments. -/
namespace FromCore
open OPAC016 Finset
set_option maxHeartbeats 1000000

structure Core (f : ZSeq) (p : ℤ) : Prop where
  nn : ∀ i, 0 ≤ f i
  left : ∀ k, k ≤ p → 0 ≤ diff f k
  right : ∀ k, p < k → diff f k ≤ 0
  midpoint : ∀ k, p-2 ≤ k → k ≤ p+3 → f (k-1)+f (k+1) ≤ 2*f k

variable {f : ZSeq} {p : ℤ}
theorem Core.turn (h : Core f p) : Turn (diff f) := by
  intro i j ij fall
  have z : p < i := by
    by_contra! a
    exact (not_lt_of_ge (h.left i a)) fall
  exact h.right _ (by omega)

theorem Core.strict (h : Core f p) (i : ℤ)
    (l : 0 < diff f i) (r : diff f (i+1) < 0) : i = p := by
  rcases lt_trichotomy i p with a|a|a
  · exact False.elim ((not_lt_of_ge (h.left (i+1) (by omega))) r)
  · exact a
  exact False.elim ((not_lt_of_ge (h.right i a)) l)

theorem Core.minor (h : Core f p) (i : ℤ) (l : p-2 ≤ i) (r : i ≤ p+3) :
    f (i-1)*f (i+1) ≤ f i*f i := by
  have z := h.midpoint i l r
  have q := mul_nonneg (sub_nonneg.mpr z)
    (show 0 ≤ 2*f i+(f (i-1)+f (i+1)) by
       have a := h.nn i; have b := h.nn (i-1); have c := h.nn (i+1); omega)
  linarith only [q,sq_nonneg (f (i-1)-f (i+1))]

theorem Core.decrease (h : Core f p) (i : ℤ) (l : p-2 ≤ i) (r : i ≤ p+3) :
    diff f (i+1) ≤ diff f i := by
  have z := h.midpoint i l r
  unfold diff
  rw [show i+1-1=i by omega]
  omega

theorem Core.five (h : Core f p) : FiveLocal.PeakTests f := by
  intro i l r
  obtain rfl := h.strict i l r
  have z := h.midpoint (i-1) (by omega) (by omega)
  have a := h.minor (i-1) (by omega) (by omega)
  have b := h.minor (i-2) (by omega) (by omega)
  rw [show i-1-1=i-2 by omega,show i-1+1=i by omega] at z a
  rw [show i-2-1=i-3 by omega,show i-2+1=i-1 by omega] at b
  have c := h.nn (i-2)
  exact ⟨by omega,by rwa [mul_comm],by rwa [mul_comm]⟩

theorem Core.slope (h : Core f p) : MixedSlope.Slope f := by
  intro i l r
  obtain rfl := h.strict i l r
  have q := h.decrease (i+1) (by omega) (by omega)
  rw [show i+1+1=i+2 by omega] at q
  omega

theorem Core.inputs (h : Core f p) : MixedSlope.Inputs f p := by
  have z := h.decrease (p-1) (by omega) (by omega)
  have a := h.decrease (p+1) (by omega) (by omega)
  have b := h.decrease (p+2) (by omega) (by omega)
  rw [show p-1+1=p by omega] at z
  rw [show p+1+1=p+2 by omega] at a
  rw [show p+2+1=p+3 by omega] at b
  have y := h.left (p-2) (by omega)
  have w := h.right (p+1) (by omega)
  exact ⟨h.left,h.right,by omega,by omega,by omega⟩

theorem Core.fivesOnly (h : Core f p) (S : Finset ℤ) (t : ℤ) (ht : 2 ≤ t)
    (full : ∀ i, diff f i ≠ 0 → i ∈ S) :
    Turn (conv S (FiveLocal.kernel t) (diff f)) :=
  FiveLocal.addFives S f full t ht h.nn h.turn h.five

open CauchyProduct

theorem Core.allOdd (h : Core f p) {a d : ℤ} {u : ZSeq} (prod : Ordered u d a)
    (size : 3 ≤ d) (S : Finset ℤ) (full : ∀ i, diff f i ≠ 0 → i ∈ S) :
    Turn (conv S (forward u d) (diff f)) :=
  arbitraryProduct prod size S f full h.turn h.slope

theorem Core.allMixed (h : Core f p) {a d : ℤ} {u : ZSeq} (prod : Ordered u d a)
    (size : 3 ≤ d) (S V : Finset ℤ) (g : ZSeq)
    (full : ∀ i, diff f i ≠ 0 → i ∈ S) (fullG : ∀ i, diff g i ≠ 0 → i ∈ V)
    (t : ℤ) (ht : 2 ≤ t)
    (id : diff g = conv S (FiveLocal.kernel t) (diff f)) :
    Turn (conv V (forward u d) (diff g)) :=
  arbitraryWithFives prod size S V f g full fullG t p h.inputs ht id h.nn h.turn h.five

#print axioms Core.minor
#print axioms Core.five
#print axioms Core.inputs
#print axioms Core.fivesOnly
#print axioms Core.allOdd
#print axioms Core.allMixed
end FromCore
