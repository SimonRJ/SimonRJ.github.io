import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Finite algebra for the Fourier argument in Part XVI.
The absolute-value axioms allow, for example, a complex transform with
real magnitudes. All analytic inputs are explicit hypotheses. -/
namespace RawTransfer
open Finset

variable {F R ι : Type*}
  [CommRing R] [CommRing F] [LinearOrder F] [IsStrictOrderedRing F]

/-- A magnitude, used for the pointwise comparison of products. -/
structure Magnitude (P : R → F) : Prop where
  nonneg (a : R) : 0 ≤ P a
  zero : P 0 = 0
  one : P 1 = 1
  add (a b : R) : P (a+b) ≤ P a + P b
  mul (a b : R) : P (a*b) ≤ P a * P b

/-- One thousand times the polynomial error, with t the squared scaled frequency. -/
def budget (t : F) : F := 5*t+2*t^2

theorem budget_nonneg {t : F} (ht : 0 ≤ t) : 0 ≤ budget t := by
  unfold budget
  positivity

theorem budget_add {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    budget a + budget b ≤ budget (a+b) := by
  unfold budget
  linarith only [mul_nonneg ha hb]

variable {P : R → F} (M : Magnitude P)
include M

/-- Two independent comparisons propagate with the sum of their error budgets. -/
theorem step (f g p q : R) (a b u v : F)
    (h1 : P g ≤ a) (h2 : P p ≤ b)
    (ha : 1000*P (f-g) ≤ a*u) (hb : 1000*P (p-q) ≤ b*v) :
    1000*P (f*p - g*q) ≤ a*b*(u+v) := by
  have a0 : 0 ≤ a := (M.nonneg _).trans h1
  have b0 : 0 ≤ b := (M.nonneg _).trans h2
  have m1 := (M.mul (f-g) p).trans (mul_le_mul_of_nonneg_left h2 (M.nonneg _))
  have m2 := (M.mul g (p-q)).trans (mul_le_mul_of_nonneg_right h1 (M.nonneg _))
  rw [show f*p-g*q=(f-g)*p+g*(p-q) by ring]
  have h := M.add ((f-g)*p) (g*(p-q))
  linarith only [h,m1,m2,mul_le_mul_of_nonneg_right ha b0,
    mul_le_mul_of_nonneg_left hb a0]

/-- A common pointwise envelope for the product. -/
theorem modulus (s : Finset ι) (f : ι → R) (a : ι → F)
    (hf : ∀ i ∈ s, P (f i) ≤ a i) :
    P (∏ i ∈ s, f i) ≤ ∏ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [M.one]
  | @insert i s hi ih =>
    have h1 := hf i (mem_insert_self _ _)
    have h2 := ih (fun j hj => hf j (mem_insert_of_mem hj))
    rw [prod_insert hi,prod_insert hi]
    exact (M.mul _ _).trans (mul_le_mul h1 h2 (M.nonneg _) ((M.nonneg _).trans h1))

/-- The finite-product error estimate in Section 1. Take t i = yᵢ² and
a i = exp (−0.4 tᵢ). Each reference value is the transform of a Gaussian. -/
theorem telescope (s : Finset ι) (f g : ι → R) (a t : ι → F)
    (ht : ∀ i ∈ s, 0 ≤ t i)
    (hf : ∀ i ∈ s, P (f i) ≤ a i)
    (hg : ∀ i ∈ s, P (g i) ≤ a i)
    (h : ∀ i ∈ s, 1000*P (f i - g i) ≤ a i * budget (t i)) :
    1000*P ((∏ i ∈ s, f i)-(∏ i ∈ s, g i)) ≤
        (∏ i ∈ s, a i) * budget (∑ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [M.zero,budget]
  | @insert i s hi ih =>
    have hti := ht i (mem_insert_self _ _)
    have hts : ∀ j ∈ s, 0 ≤ t j := fun j hj => ht j (mem_insert_of_mem hj)
    have hfs : ∀ j ∈ s, P (f j) ≤ a j := fun j hj => hf j (mem_insert_of_mem hj)
    have hgi := hg i (mem_insert_self _ _)
    have hstep := ih hts hfs (fun j hj => hg j (mem_insert_of_mem hj))
        (fun j hj => h j (mem_insert_of_mem hj))
    have cmp := modulus M s f a hfs
    have this := step M (f i) (g i) _ _ _ _ _ _ hgi cmp
        (h i (mem_insert_self _ _)) hstep
    rw [prod_insert hi,prod_insert hi,prod_insert hi,sum_insert hi]
    exact this.trans (mul_le_mul_of_nonneg_left
      (budget_add hti (sum_nonneg hts))
      (mul_nonneg ((M.nonneg _).trans hgi) ((M.nonneg _).trans cmp)))

end RawTransfer

namespace RawTransfer
open Finset
variable {F R ι : Type*}
  [CommRing R] [CommRing F] [LinearOrder F] [IsStrictOrderedRing F]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem exp_product (s : Finset ι) (g : F → R) (t : ι → F)
    (hg0 : g 0 = 1) (hg : ∀ x y, g (x+y) = g x * g y) :
    (∏ i ∈ s, g (t i)) = g (∑ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hg0]
  | @insert i s hi ih => rw [prod_insert hi,sum_insert hi,hg,ih]

/-- The small-frequency comparison, with the total and individual arguments
expressed in squared units. The exponential laws are explicit hypotheses. -/
theorem small_frequency {P : R → F} (M : Magnitude P)
    (s : Finset ι) (f : ι → R) (a : F → F) (g : F → R)
    (t : ι → F) (total : F)
    (ha0 : a 0 = 1) (ha : ∀ x y, a (x+y) = a x * a y)
    (hg0 : g 0 = 1) (hg : ∀ x y, g (x+y) = g x * g y)
    (ht : ∀ i ∈ s, 0 ≤ t i)
    (hs : ∑ i ∈ s, t i = total) (hmax : total ≤ 16)
    (hf : ∀ i ∈ s, t i ≤ 16 → P (f i) ≤ a (t i))
    (href : ∀ x, 0 ≤ x → x ≤ 16 → P (g x) ≤ a x)
    (h : ∀ i ∈ s, t i ≤ 64 → 1000 * P (f i - g (t i)) ≤ a (t i) * budget (t i)) :
    1000 * P ((∏ i ∈ s, f i) - g total) ≤ a total * budget total := by
  have loc : ∀ i ∈ s, t i ≤ 16 := by
    intro i hi
    exact (single_le_sum ht hi).trans (hs.le.trans hmax)
  have ans := telescope M s f (fun i => g (t i)) (fun i => a (t i)) t ht
    (fun i hi => hf i hi (loc i hi))
    (fun i hi => href _ (ht i hi) (loc i hi))
    (fun i hi => h i hi ((loc i hi).trans (by norm_num)))
  rw [exp_product s g t hg0 hg,exp_product s a t ha0 ha,hs] at ans
  exact ans

/-- The scale bounds from the variance comparisons after summing. -/
theorem scale {σ τ : F} (hσ : 0 ≤ σ) (hτ : 39 ≤ τ)
    (lo : 99*τ^2 ≤ 100*σ^2) (hi : 100*σ^2 ≤ 101*τ^2) :
    994*τ ≤ 1000*σ ∧ 1000*σ ≤ 1006*τ ∧ 38 ≤ σ := by
  have ht : 0 < τ := by linarith
  have l : 994*τ ≤ 1000*σ := by
    by_contra! z
    have u := mul_pos (sub_pos.mpr z) (show 0 < 994*τ+1000*σ by positivity)
    linarith only [u,lo,sq_nonneg τ]
  have r : 1000*σ ≤ 1006*τ := by
    by_contra! z
    have u := mul_pos (sub_pos.mpr z) (show 0 < 1000*σ+1006*τ by positivity)
    linarith only [u,hi,sq_nonneg τ]
  exact ⟨l,r,by linarith only [l,hτ]⟩

/-- Scalar transfer for (A), where d = j − 1/2 − ν and v = d/τ.
The last two hypotheses are the Gaussian slope and inversion bounds. -/
theorem slope {σ τ d v g left current : F} (ht : 0 < τ)
    (l : 994*τ ≤ 1000*σ) (r : 1000*σ ≤ 1006*τ)
    (lo : 6*σ ≤ 100*d) (hi : 5*d ≤ 13*σ) (hv : τ*v = d)
    (ref : 5964 ≤ 100000*v → 5000*v ≤ 13078 → 1000*g ≤ -23)
    (err : |1000*(τ^2*(current-left)-g)| ≤ 18) :
    current-left < 0 := by
  have low : 5964 ≤ 100000*v := by
    apply le_of_mul_le_mul_left _ ht
    linarith only [lo,l,hv]
  have high : 5000*v ≤ 13078 := by
    apply le_of_mul_le_mul_left _ ht
    linarith only [hi,r,hv]
  apply lt_of_mul_lt_mul_left _ (sq_nonneg τ)
  linarith only [ref low high, (abs_le.mp err).2]

/-- Scalar transfer for (B), where d = j − ν. -/
theorem concavity {σ τ d z g left current right : F} (ht : 0 < τ)
    (r : 1000*σ ≤ 1006*τ) (hd : 5*|d| ≤ σ) (hz : τ*z = d)
    (ref : 5000*|z| ≤ 1006 → 100*g ≤ -37)
    (err : |100*(τ^3*(left-2*current+right)-g)| ≤ 5) :
    left + right < 2*current := by
  have bound : 5000*|z| ≤ 1006 := by
    apply le_of_mul_le_mul_left _ ht
    rcases le_total 0 z with h | h
    · rw [abs_of_nonneg h]
      linarith only [hd,r,hz,le_abs_self d]
    · rw [abs_of_nonpos h]
      linarith only [hd,r,hz,neg_le_abs d]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ τ^3 by positivity)
  linarith only [ref bound,(abs_le.mp err).2]

/-- Scalar transfer for (C). The integers giving the near ceiling and
far floor are represented by their displacements d and b from the mean. -/
theorem heights {σ τ d b x y g j near far : F} (ht : 39 ≤ τ)
    (l : 994*τ ≤ 1000*σ) (r : 1000*σ ≤ 1006*τ)
    (dlo : 192*σ ≤ 100*d) (dhi : 100*d ≤ 192*σ+100)
    (blo : 258*σ-100 ≤ 100*b)
    (hx : τ*x = d) (hy : τ*y = b)
    (ref : 0 < x → 3800000*x ≤ 192*1006*38+100000 →
        258*994*38-100000 ≤ 3800000*y → 1000*(g-2*j) ≥ 26)
    (nearErr : |10000*(τ*near-g)| ≤ 77)
    (farErr : |10000*(τ*far-j)| ≤ 77) :
    2*far ≤ near := by
  have pos : 0 < τ := by linarith
  have xp : 0 < x := by
    apply lt_of_mul_lt_mul_left _ pos.le
    linarith only [l,ht,dlo,hx]
  have xn : 3800000*x ≤ 192*1006*38+100000 := by
    apply le_of_mul_le_mul_left _ pos
    linarith only [ht,r,dhi,hx]
  have yf : 258*994*38-100000 ≤ 3800000*y := by
    apply le_of_mul_le_mul_left _ pos
    linarith only [ht,l,blo,hy]
  apply le_of_mul_le_mul_left _ pos
  linarith only [ref xp xn yf, (abs_le.mp nearErr).1, (abs_le.mp farErr).2]

#print axioms small_frequency
#print axioms scale
#print axioms slope
#print axioms concavity
#print axioms heights
end RawTransfer
