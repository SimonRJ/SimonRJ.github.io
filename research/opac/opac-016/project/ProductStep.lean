import Repair
namespace CauchyProduct
open OPAC016 Finset
set_option maxHeartbeats 2500000

structure Head (u : ZSeq) : Prop where
  normalized : u 0=1
  first : 6 ≤ u 1
  low : u 1*u 1 ≤ 2*u 2
  high : 6*(u 2-u 1*u 1) ≤ u 1*(u 1-5)
  third : u 1*(u 1-1) ≤ 2*(u 1*u 2-u 3)
  fourth : u 1^4 ≤ 10*(u 1*u 3-u 4)

structure Regular (u : ZSeq) (d : ℤ) : Prop extends Head u where
  supp : Supported u d
  lc : ∀ i, 2 ≤ i → 0 ≤ Q u i

variable {u v : ZSeq} {d e : ℤ}
theorem Regular.nn (r : Regular u d) (i : ℤ) : 0 ≤ u i := by
  by_cases t : 0 ≤ i ∧ i ≤ d
  · exact ((r.supp i).1 t).le
  rw [(r.supp i).2 (by omega)]

theorem Regular.signs (r : Regular u d) : Signs u := by
  apply signsFromRatios r.supp r.nn r.lc
  unfold lam minor
  rw [show (3:ℤ)-1=2 by omega,show (1:ℤ)-1=0 by omega,r.normalized,one_mul]
  have h := r.first
  have w := mul_nonneg (show 0 ≤ u 1 by omega) (show 0 ≤ u 1-1 by omega)
  have := r.third
  omega

theorem rowSupport (ru : Regular u d) (rv : Regular v e) :
    Supported (row u v) (d+e) := by
  have d0 : 0 ≤ d := by
    by_contra! t
    have z := (ru.supp 0).2 (Or.inr t)
    rw [ru.normalized] at z
    omega
  have e0 : 0 ≤ e := by
    by_contra! t
    have z := (rv.supp 0).2 (Or.inr t)
    rw [rv.normalized] at z
    omega
  intro i
  unfold row
  constructor
  · intro h
    have n : ∀ j ∈ I i, 0 ≤ u j * v (i-j) :=
      fun j _ => mul_nonneg (ru.nn j) (rv.nn _)
    have t : min i d ∈ I i := (memI _ _).mpr (by omega)
    have p := mul_pos ((ru.supp (min i d)).1 (by omega)) ((rv.supp (i-min i d)).1 (by omega))
    exact lt_of_lt_of_le p (single_le_sum n t)
  intro h
  apply sum_eq_zero
  intro j hj
  rw [memI] at hj
  by_cases z : j ≤ d
  · rw [(rv.supp (i-j)).2 (by omega),mul_zero]
  rw [(ru.supp j).2 (by omega),zero_mul]

theorem headRows (u v : ZSeq) (h : u 0=1) (g : v 0=1) :
    row u v 0 = 1 ∧
    row u v 1 = u 1+v 1 ∧
    row u v 2 = u 2+v 2+u 1*v 1 ∧
    row u v 3 = u 3+v 3+u 1*v 2+u 2*v 1 ∧
    row u v 4 = u 4+v 4+u 1*v 3+u 2*v 2+u 3*v 1 := by
  have i0 : I 0 = {0} := by ext x; simp only [memI,mem_singleton]; omega
  have i1 : I 1 = {0,1} := by ext x; simp only [memI,mem_insert,mem_singleton]; omega
  have i2 : I 2 = {0,1,2} := by ext x; simp only [memI,mem_insert,mem_singleton]; omega
  have i3 : I 3 = {0,1,2,3} := by ext x; simp only [memI,mem_insert,mem_singleton]; omega
  have i4 : I 4 = {0,1,2,3,4} := by ext x; simp only [memI,mem_insert,mem_singleton]; omega
  unfold row
  rw [i0,i1,i2,i3,i4]
  repeat' rw [sum_insert (by decide)]
  simp only [sum_singleton,sub_self,sub_zero,h,g,one_mul,mul_one,
    show (2:ℤ)-1=1 by omega,show (3:ℤ)-1=2 by omega,show (3:ℤ)-2=1 by omega,
    show (4:ℤ)-1=3 by omega,show (4:ℤ)-2=2 by omega,show (4:ℤ)-3=1 by omega]
  repeat' apply And.intro
  all_goals ring_nf

theorem crossFourth (a b x y : ℤ) (pa : 0 ≤ a) (pb : 0 ≤ b)
    (lx : a*a ≤ 2*x) (ly : b*b ≤ 2*y)
    (ux : 6*(x-a*a) ≤ a*(a-5)) (uy : 6*(y-b*b) ≤ b*(b-5)) :
    (a+b)^4 ≤ a^4+b^4+10*((a+b)*(a*y+b*x)-x*y) := by
  have hx : 0 ≤ 3*a*a-2*x := by nlinarith only [ux,pa,mul_self_nonneg a]
  have hy : 0 ≤ 3*b*b-2*y := by nlinarith only [uy,pb,mul_self_nonneg b]
  have l := mul_nonneg (sub_nonneg.mpr lx) (show 0 ≤ 3*b*b-2*y from hy)
  have r := mul_nonneg (sub_nonneg.mpr ly) (show 0 ≤ 3*a*a-2*x from hx)
  have z := mul_nonneg (mul_nonneg pa pb)
    (show 0 ≤ 2*x+2*y-(a*a+b*b) by omega)
  have t : 0 ≤ a*b*(a*a+b*b) :=
    mul_nonneg (mul_nonneg pa pb) (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
  linarith only [l,r,z,t,mul_self_nonneg (a*b)]

theorem keepHead (hu : Head u) (hv : Head v) : Head (row u v) := by
  obtain ⟨z,a,b,c,d⟩ := headRows u v hu.normalized hv.normalized
  have p := hu.first
  have q := hv.first
  have ab := mul_nonneg (show 0 ≤ u 1 by omega) (show 0 ≤ v 1 by omega)
  constructor
  · exact z
  · omega
  · rw [a,b]; linarith only [hu.low,hv.low]
  · rw [a,b]; linarith only [hu.high,hv.high,ab]
  · rw [a,b,c]
    have e := mul_nonneg ab (show 0 ≤ u 1 + v 1 - 1 by omega)
    linarith only [hu.third,hv.third,e]
  rw [a,c,d]
  have r := crossFourth _ _ _ _ (by omega : 0 ≤ u 1) (by omega : 0 ≤ v 1)
      hu.low hv.low hu.high hv.high
  linarith only [hu.fourth,hv.fourth,r]

theorem next (hu : Regular u d) (hv : Regular v e) (cmp : Comparison u v) :
    Regular (row u v) (d+e) :=
  ⟨keepHead hu.toHead hv.toHead,rowSupport hu hv,
   keepsExceptFirst hu.nn hv.nn ((hu.supp _).2 (by omega)) ((hv.supp _).2 (by omega))
      hu.signs hv.signs cmp⟩

#print axioms rowSupport
#print axioms headRows
#print axioms crossFourth
#print axioms keepHead
#print axioms next
end CauchyProduct
