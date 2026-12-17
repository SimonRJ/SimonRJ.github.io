import ProductStep
import MixedSlope
namespace CauchyProduct
open OPAC016 Finset
set_option maxHeartbeats 2400000

/-- Linear inequalities that pass to a larger product. -/
structure Estimates (v : ZSeq) (a : ℤ) : Prop where
  short : ∀ n : ℤ, 0 ≤ n → n ≤ 3 → a*v n ≤ 3*v (n+1)
  adjacent : ∀ n : ℤ, v n ≤ v (n+1) + v (n-1)
  transfer : ∀ z : ℤ, 12 ≤ z → 5*z ≤ 7*a → ∀ n : ℤ,
    5*z^2*v n ≤ 30*z*v (n+1) + 3*z^4*v (n-2)

structure Atom (u : ZSeq) (d : ℤ) : Prop extends Regular u d where
  exceptional : 0 ≤ delta u
  estimates : Estimates u (u 1)

variable {u v : ZSeq} {d e : ℤ}

theorem Regular.coeffs (r : Regular u d) :
    lead u = u 1 ∧ delta u = u 2-u 1*u 1 ∧ lam u = u 1*u 2-u 3 ∧
    rho u = u 1*u 3-u 4 := by
  have h := (r.supp (-1)).2 (by omega)
  unfold lead delta lam rho minor
  simp only [show (1:ℤ)-1=0 by omega,show (2:ℤ)-1=1 by omega,show (3:ℤ)-1=2 by omega,
    show (4:ℤ)-1=3 by omega,show (0:ℤ)-1= -1 by omega,r.normalized,h,one_mul,zero_mul,sub_zero]
  simp [neg_sub]

theorem Regular.constants (r : Regular u d) :
    0 ≤ u 1 ∧ 6*delta u ≤ (u 1)^2 ∧ 10*rho u ≥ (u 1)^4 ∧ 0 ≤ rho u ∧ u 1 ≤ lam u := by
  obtain ⟨_,a,b,c⟩ := r.coeffs
  have z := r.first
  have q := r.high
  have w := r.third
  have t := r.fourth
  have y := mul_nonneg (show 0 ≤ u 1 by omega) (show 0 ≤ u 1-3 by omega)
  rw [a,b,c]
  refine ⟨by omega,?_,t,?_,?_⟩
  · linarith only [z,q]
  · have := show 0 ≤ (u 1)^4 by positivity
    omega
  linarith only [w,y]

theorem Regular.short (r : Regular u d) (s : Regular v e) (m : ℤ)
    (grow : u 1*v (m-1) ≤ 6*v m) : delta u*v (m-1) ≤ lead u*v m := by
  rw [r.coeffs.1]
  have a := mul_le_mul_of_nonneg_right r.constants.2.1 (s.nn (m-1))
  have b := mul_le_mul_of_nonneg_left grow r.constants.1
  linarith only [a,b]

theorem Regular.twoSteps (r : Regular u d) (n : ℤ) (hn : 2 ≤ n) :
    6*u n ≤ 7*u 1^2*u (n-2) := by
  have z : u n ≤ u 2*u (n-2) := by
    by_cases t : n=2
    · rw [t,sub_self,r.normalized,mul_one]
    have a := r.signs 1 n (by omega) (by omega)
    unfold minor at a
    rw [show (1:ℤ)-1=0 by omega,r.normalized,one_mul] at a
    by_cases eq : n=3
    · rw [eq,show (3:ℤ)-1=2 by omega] at a
      rw [eq,show (3:ℤ)-2=1 by omega,mul_comm]
      omega
    have b := r.signs 2 (n-1) (by omega) (by omega)
    unfold minor at b
    rw [show (2:ℤ)-1=1 by omega,show n-1-1=n-2 by omega] at b
    omega
  have x := r.constants.2.1
  rw [r.coeffs.2.1] at x
  have y := mul_le_mul_of_nonneg_right (show 6*u 2 ≤ 7*u 1^2 by linarith only [x]) (r.nn (n-2))
  linarith only [z,y]

theorem Regular.large (r : Regular u d) (s : Regular v e) (m : ℤ)
    (hm : 3 ≤ m) (big : 7*v 1 ≤ 5*u 1) :
    delta u*v (m-1) ≤ rho u*v (m-3) := by
  have a := s.twoSteps (m-1) (by omega)
  rw [show m-1-2=m-3 by omega] at a
  have z := mul_le_mul_of_nonneg_left big (show 0 ≤ 5*u 1+7*v 1 by
    have := r.constants.1; have := s.constants.1; omega)
  have b : 35*v 1^2 ≤ 18*u 1^2 := by linarith only [z,sq_nonneg (u 1)]
  have c := mul_le_mul_of_nonneg_right b (s.nn (m-3))
  have f := mul_le_mul_of_nonneg_left (show 5*v (m-1) ≤ 3*u 1^2*v (m-3) by
    linarith only [a,c]) (sq_nonneg (u 1))
  have g := mul_le_mul_of_nonneg_right r.constants.2.2.1 (s.nn (m-3))
  have h := mul_le_mul_of_nonneg_right r.constants.2.1 (s.nn (m-1))
  linarith only [f,g,h]

theorem Regular.reach (r : Regular u d) (s : Regular v e) (m z : ℤ)
    (est : Estimates v z) (bound : 5*u 1 ≤ 7*z) :
    delta u*v (m-1) ≤ lead u*v m + lam u*v (m-2) + rho u*v (m-3) := by
  rw [r.coeffs.1]
  obtain ⟨a,b,c,h,k⟩ := r.constants
  have g := mul_nonneg h (s.nn (m-3))
  have l := mul_nonneg (a.trans k) (s.nn (m-2))
  by_cases q : 12 ≤ u 1
  · have t := est.transfer _ q bound (m-1)
    rw [show m-1+1=m by omega, show m-1-2=m-3 by omega] at t
    have i := mul_le_mul_of_nonneg_right b (s.nn (m-1))
    have j := mul_le_mul_of_nonneg_right c (s.nn (m-3))
    linarith only [t,i,j,l]
  have y := r.high
  rw [←r.coeffs.2.1] at y
  have w : delta u ≤ u 1 := by
    have z := mul_nonneg a (show 0 ≤ 11-u 1 by omega)
    linarith only [y,z]
  have t := est.adjacent (m-1)
  rw [show m-1+1=m by omega,show m-1-1=m-2 by omega] at t
  have i := mul_le_mul_of_nonneg_right w (s.nn (m-1))
  have j := mul_le_mul_of_nonneg_right k (s.nn (m-2))
  have b' := mul_le_mul_of_nonneg_left t a
  linarith only [i,j,b',g]

theorem compareRows (ru : Atom u d) (rv : Regular v e) (est : Estimates v (u 1))
    : Comparison u v := by
  have x := ru.toRegular
  have u0 := x.constants.1
  have v0 := rv.constants.1
  constructor
  · exact ru.exceptional
  · intro m l h
    apply x.short rv
    have j := est.short (m-1) (by omega) (by omega)
    rw [show m-1+1=m by omega] at j
    have := rv.nn m
    omega
  · intro m l h
    by_cases q : 7*u 1 ≤ 5*v 1
    · have z := rv.large x m l q
      have y := mul_nonneg (show 0 ≤ lead v by rwa [rv.coeffs.1]) (x.nn m)
      omega
    have j := ru.estimates.short (m-1) (by omega) (by omega)
    rw [show m-1+1=m by omega] at j
    have w := mul_le_mul_of_nonneg_right (show v 1 ≤ 2*u 1 by omega) (x.nn (m-1))
    have y := rv.short x m (by linarith only [w,j])
    have z := mul_nonneg rv.constants.2.2.2.1 (x.nn (m-3))
    omega
  · intro m _
    exact x.reach rv m (u 1) est (by omega)
  intro m l
  by_cases q : 7*u 1 ≤ 5*v 1
  · have z := rv.large x m (by omega) q
    have y := mul_nonneg (show 0 ≤ lead v by rwa [rv.coeffs.1]) (x.nn m)
    have j := mul_nonneg (v0.trans rv.constants.2.2.2.2) (x.nn (m-2))
    omega
  exact rv.reach x m (u 1) ru.estimates (by omega)

theorem Estimates.weaken {a b : ℤ} (h : Estimates v b) (le : a ≤ b)
    (nn : ∀ i, 0 ≤ v i) : Estimates v a := by
  refine ⟨?_,h.adjacent,?_⟩
  · intro n l m
    exact (mul_le_mul_of_nonneg_right le (nn n)).trans (h.short n l m)
  intro z l q n
  exact h.transfer z l (by omega) n

theorem extendRange (rv : Regular v e) (u : ZSeq) (m t : ℤ) (le : m ≤ t) :
    row u v m = ∑ i ∈ I t, u i*v (m-i) := by
  apply sum_subset
  · intro i h; rw [memI] at *; omega
  intro i hi hn
  rw [memI] at hi hn
  rw [(rv.supp (m-i)).2 (by omega),mul_zero]

theorem keepEstimates (ru : Regular u d) (rv : Regular v e) (a : ℤ) (est : Estimates v a) :
    Estimates (row u v) a := by
  constructor
  · intro n lo hi
    rw [extendRange rv u n (n+1) (by omega)]
    unfold row
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro i h
    rw [memI] at h
    by_cases w : i ≤ n
    · have j := mul_le_mul_of_nonneg_left (est.short (n-i) (by omega) (by omega)) (ru.nn i)
      rw [show n-i+1=n+1-i by omega] at j
      linarith only [j]
    rw [(rv.supp (n-i)).2 (by omega),mul_zero,mul_zero]
    exact mul_nonneg (by omega) (mul_nonneg (ru.nn i) (rv.nn _))
  · intro n
    rw [extendRange rv u n (n+1) (by omega),extendRange rv u (n-1) (n+1) (by omega)]
    unfold row
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro i _
    have j := mul_le_mul_of_nonneg_left (est.adjacent (n-i)) (ru.nn i)
    rwa [show n-i+1=n+1-i by omega,show n-i-1=n-1-i by omega,mul_add] at j
  intro z l q n
  rw [extendRange rv u n (n+1) (by omega),extendRange rv u (n-2) (n+1) (by omega)]
  unfold row
  rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  have j := mul_le_mul_of_nonneg_left (est.transfer z l q (n-i)) (ru.nn i)
  rw [show n-i+1=n+1-i by omega,show n-i-2=n-2-i by omega] at j
  linarith only [j]

/-- An ordered product of any positive number of single-size raw rows.
    The right-hand subproduct contains the larger lengths. -/
inductive Ordered : ZSeq → ℤ → ℤ → Prop where
  | one {u : ZSeq} {d : ℤ} : Atom u d → Ordered u d (u 1)
  | add {u v : ZSeq} {d e b : ℤ} : Atom u d → Ordered v e b → u 1 ≤ b →
        Ordered (row u v) (d+e) (u 1)

theorem descending {a : ℤ} (h : Ordered u d a) : Regular u d ∧ Estimates u a ∧ a ≤ u 1 := by
  induction h with
  | one p => exact ⟨p.toRegular,p.estimates,le_rfl⟩
  | @add u v d e b p _ ord ih =>
    obtain ⟨rv,est,l⟩ := ih
    have w := est.weaken ord rv.nn
    have s := compareRows p rv w
    have eq := (headRows u v p.normalized rv.normalized).2.1
    have n := rv.nn 1
    exact ⟨next p.toRegular rv s,keepEstimates p.toRegular rv (u 1) w,by omega⟩

/-- Return to the forward orientation, retaining the defect margin. -/
def forward (u : ZSeq) (d : ℤ) : ZSeq := fun i => u (d-i)

theorem intoSlope {a : ℤ} (h : Ordered u d a) (size : 3 ≤ d) :
    MixedSlope.Product (forward u d) d (u 1) (u 2) (u 3) := by
  have r := (descending h).1
  constructor
  · exact size
  · intro i
    constructor
    · intro p; exact (r.supp (d-i)).1 (by omega)
    intro p; exact (r.supp (d-i)).2 (by omega)
  · unfold forward; rw [sub_self,r.normalized]
  · unfold forward; rw [show d-(d-1)=1 by omega]
  · unfold forward; rw [show d-(d-2)=2 by omega]
  · unfold forward; rw [show d-(d-3)=3 by omega]
  · linarith only [r.high,r.third,r.first]
  intro i hi
  have w := r.lc (d-i) (by omega)
  unfold Q at w
  unfold forward
  rw [show d-(i-1)=d-i+1 by omega,show d-(i+1)=d-i-1 by omega,mul_comm]
  omega

#print axioms Regular.twoSteps
#print axioms Regular.large
#print axioms Regular.reach
#print axioms compareRows
#print axioms keepEstimates
#print axioms descending
#print axioms intoSlope
end CauchyProduct

namespace CauchyProduct
open OPAC016 Finset

theorem arbitraryProduct {a d : ℤ} {u : ZSeq} (h : Ordered u d a) (size : 3 ≤ d)
    (S : Finset ℤ) (f : ZSeq) (full : ∀ i, diff f i ≠ 0 → i ∈ S)
    (turn : Turn (diff f)) (tests : MixedSlope.Slope f) :
    Turn (conv S (forward u d) (diff f)) :=
  MixedSlope.addProduct (intoSlope h size) S f full turn tests

theorem arbitraryWithFives {a d : ℤ} {u : ZSeq} (h : Ordered u d a) (size : 3 ≤ d)
    (S V : Finset ℤ) (f g : ZSeq) (full : ∀ i, diff f i ≠ 0 → i ∈ S)
    (fullG : ∀ i, diff g i ≠ 0 → i ∈ V)
    (t p : ℤ) (e : MixedSlope.Inputs f p) (ht : 2 ≤ t)
    (id : diff g = conv S (FiveLocal.kernel t) (diff f))
    (nn : ∀ i, 0 ≤ f i) (turn : Turn (diff f)) (tests : FiveLocal.PeakTests f) :
    Turn (conv V (forward u d) (diff g)) :=
  MixedSlope.mixed (intoSlope h size) S V f g full fullG t p e ht id nn turn tests

#print axioms arbitraryProduct
#print axioms arbitraryWithFives
end CauchyProduct
