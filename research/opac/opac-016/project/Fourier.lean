import Margin
import Edges

namespace Fourier
variable {α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]

theorem squareBudget (J a b A B box : α)
    (hj : 300 ≤ J) (ha : 1 ≤ 1000*A) (hb : 1 ≤ 1000*B)
    (h : 4*J*(a^2*A+b^2*B) ≤ box) :
    40*J*(a^2+b^2) ≤ 10000*box := by
  have jp : 0 ≤ J := by linarith
  have u := mul_le_mul_of_nonneg_left ha (mul_nonneg jp (sq_nonneg a))
  have v := mul_le_mul_of_nonneg_left hb (mul_nonneg jp (sq_nonneg b))
  linarith only [u,v,h]

theorem integralBudget (J V box ann secondary far : α)
    (hj : 300 ≤ J) (hv : 121 ≤ V)
    (hmain : 40*J*V ≤ 10000*box)
    (hann : -(J*V) ≤ 10000*ann)
    (hsecondary : -J ≤ 1000*secondary) (hfar : -1 ≤ far) :
    0 < box+ann+secondary+far := by
  have jv := mul_le_mul_of_nonneg_left hv (show 0 ≤ J by linarith)
  linarith only [hj,jv,hmain,hann,hsecondary,hfar]

theorem tilted (l m r L R c : α)
    (hprod : L*R = l*r) (hp : 0 ≤ L) (hq : 0 ≤ R)
    (hc : 0 ≤ c) (hs : 0 < c*(2*m-L-R)) :
    l*r < m*m := by
  have h := pos_of_mul_pos_right hs hc
  have t : 0 < 2*m+(L+R) := by linarith
  have u := mul_pos h t
  nlinarith only [u,sq_nonneg (L-R),hprod]

theorem coverage (m : Edges.Row)
    (central : ∀ s i, 2049 ≤ s → 4*s ≤ i → 50*i ≤ 311*s → 0 ≤ Edges.det m s i)
    (missing : ∀ s i, 2049 ≤ s → 311*s < 50*i → i < 7*s → 0 ≤ Edges.det m s i)
    (s i : ℕ) (hs : 2049 ≤ s) (lo : 4*s < i) (hi : i < 7*s) :
    0 ≤ Edges.det m s i := by
  by_cases h : 50*i ≤ 311*s
  · exact central s i hs lo.le h
  exact missing s i hs (by omega) hi

#print axioms squareBudget
#print axioms integralBudget
#print axioms tilted
#print axioms coverage
end Fourier
