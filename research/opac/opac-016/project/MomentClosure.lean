import MomentWeights

/-! Raw moment closure in Section 7, through order eight. -/
namespace RawMoments
open Finset
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {M N : ℕ → F} {a b : F}
set_option maxHeartbeats 1500000

theorem order3 (w : Shares a b) (h : Standard M) (k : Standard N) :
    box (combine a b M N 3) (-(1/1000)) (1/1000) := by
  have ha := w.ha
  have hb := w.hb
  have r :=
      ((k.three.scale (b^3) (by positivity)).add
      (h.three.scale (a^3) (by positivity)))
  refine box.enlarge (box.congr r ?_) ?_ ?_
  · norm_num [combine, sum_range_succ, Nat.choose, h.zero, k.zero, h.one, k.one, h.two, k.two]
  all_goals linarith only [w.c3]

theorem order4 (w : Shares a b) (h : Standard M) (k : Standard N) :
    box (combine a b M N 4) (2999/1000) (3003/1000) := by
  have ha := w.ha
  have hb := w.hb
  have u : 0 ≤ a^2*b^2 := by positivity
  have r :=
      (((k.four.scale (b^4) (by positivity)).add
      ((exactBox (1:F)).scale (6*a^2*b^2) (by positivity))).add
      (h.four.scale (a^4) (by positivity)))
  refine box.enlarge (box.congr r ?_) ?_ ?_
  · norm_num [combine, sum_range_succ, Nat.choose, h.zero, k.zero, h.one, k.one, h.two, k.two]
  all_goals linarith only [w.c4,u]

theorem order5 (w : Shares a b) (h : Standard M) (k : Standard N) :
    box (combine a b M N 5) (-(15/1000)) (15/1000) := by
  have ha := w.ha
  have hb := w.hb
  have u : 0 ≤ a^2*b^2 := by positivity
  have r :=
      ((((k.five.scale (b^5) (by positivity)).add
      (k.three.scale (10*a^2*b^3) (by positivity))).add
      (h.three.scale (10*a^3*b^2) (by positivity))).add
      (h.five.scale (a^5) (by positivity)))
  refine box.enlarge (box.congr r ?_) ?_ ?_
  · norm_num [combine, sum_range_succ, Nat.choose, h.zero, k.zero, h.one, k.one, h.two, k.two]
  all_goals linarith only [w.c5,w.d5,u]

theorem order6 (w : Shares a b) (h : Standard M) (k : Standard N) :
    box (combine a b M N 6) (1498/100) (1505/100) := by
  have ha := w.ha
  have hb := w.hb
  have u : 0 ≤ a^2*b^2 := by positivity
  have r :=
      (((((k.six.scale (b^6) (by positivity)).add
      (k.four.scale (15*a^2*b^4) (by positivity))).add
      ((h.three.symMul k.three).scale (20*a^3*b^3) (by positivity))).add
      (h.four.scale (15*a^4*b^2) (by positivity))).add
      (h.six.scale (a^6) (by positivity)))
  refine box.enlarge (box.congr r ?_) ?_ ?_
  · norm_num [combine, sum_range_succ, Nat.choose, h.zero, k.zero, h.one, k.one, h.two, k.two]
  all_goals linarith only [w.c6,w.d6,w.odd6,u]

theorem order7 (w : Shares a b) (h : Standard M) (k : Standard N) :
    box (combine a b M N 7) (-(15/100)) (15/100) := by
  have ha := w.ha
  have hb := w.hb
  have u : 0 ≤ a^2*b^2 := by positivity
  have r :=
      ((((((k.seven.scale (b^7) (by positivity)).add
      (k.five.scale (21*a^2*b^5) (by positivity))).add
      ((h.three.symMul (k.four.symmetric (by norm_num))).scale (35*a^3*b^4) (by positivity))).add
      (((h.four.symmetric (by norm_num)).symMul k.three).scale (35*a^4*b^3) (by positivity))).add
      (h.five.scale (21*a^5*b^2) (by positivity))).add
      (h.seven.scale (a^7) (by positivity)))
  refine box.enlarge (box.congr r ?_) ?_ ?_
  · norm_num [combine, sum_range_succ, Nat.choose, h.zero, k.zero, h.one, k.one, h.two, k.two]
  all_goals linarith only [w.c7,w.d7,w.odd7,u]

theorem order8 (w : Shares a b) (h : Standard M) (k : Standard N) :
    box (combine a b M N 8) 104 106 := by
  have ha := w.ha
  have hb := w.hb
  have u : 0 ≤ a^6*b^2 := by positivity
  have v : 0 ≤ a^2*b^6 := by positivity
  have z : 0 ≤ a^4*b^4 := by positivity
  have r :=
      (((((((k.eight.scale (b^8) (by positivity)).add
      (k.six.scale (28*a^2*b^6) (by positivity))).add
      ((h.three.symMul k.five).scale (56*a^3*b^5) (by positivity))).add
      ((h.four.positiveMul k.four (by norm_num) (by norm_num)).scale (70*a^4*b^4) (by positivity))).add
      ((h.five.symMul k.three).scale (56*a^5*b^3) (by positivity))).add
      (h.six.scale (28*a^6*b^2) (by positivity))).add
      (h.eight.scale (a^8) (by positivity)))
  refine box.enlarge (box.congr r ?_) ?_ ?_
  · norm_num [combine, sum_range_succ, Nat.choose, h.zero, k.zero, h.one, k.one, h.two, k.two]
  all_goals linarith only [w.c8,w.odd8,u,v,z]

theorem Standard.combine {M N : ℕ → F} (h : Standard M) (k : Standard N)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a^2+b^2 = 1) :
    Standard (RawMoments.combine a b M N) := by
  have w := shares ha hb e
  refine ⟨?_,?_,?_,order3 w h k, order4 w h k, order5 w h k,
    order6 w h k, order7 w h k, order8 w h k⟩
  · norm_num [RawMoments.combine, sum_range_succ, Nat.choose,h.zero,k.zero]
  · norm_num [RawMoments.combine, sum_range_succ, Nat.choose,h.zero,k.zero,h.one,k.one]
  · norm_num [RawMoments.combine, sum_range_succ, Nat.choose,h.zero,k.zero,h.one,k.one,h.two,k.two]
    linarith only [e]

theorem Standard.product {ι κ : Type*} {S : Finset ι} {T : Finset κ}
    {p X : ι → F} {q Y : κ → F}
    (h : Standard (moment S p X)) (k : Standard (moment T q Y))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a^2+b^2 = 1) :
    Standard (moment (S ×ˢ T) (fun z => p z.1 * q z.2) (fun z => a*X z.1 + b*Y z.2)) := by
  rw [product_moment]
  exact h.combine k ha hb e

#print axioms Standard.combine
#print axioms Standard.product
end RawMoments
