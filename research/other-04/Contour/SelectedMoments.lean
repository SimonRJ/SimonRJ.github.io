import Contour.CofinalProfiles

/-!
# Unconditional moment estimates for the retained profiles

m = 0, 1 and 3 correspond to powers 1, 2 and 4 of the cycle length.
Errors are measured against explicit finite geometric means.
-/
noncomputable section
open Finset Real
namespace Contour.Tilt
open OPAC038 OPAC038.Tilt
open Singletons
variable [Setup]
variable {d n M L : ℕ} {f : ℕ → ℕ}

namespace Moments

def cutoff (d : ℕ) := scale d * (82+48*d)
def error (d : ℕ) := (scale d:ℝ)*√(cutoff d:ℝ)*factor d

theorem range_cut (h : 64 ≤ d) :
    0 < cutoff d ∧ cutoff d ≤ width d := by
  have u := (scale_big h).2
  have t : 2^d ≤ scale d := (Nat.pow_le_pow_right (by decide) (by omega : d ≤ 8*d)).trans (scale_low d)
  have v := adequate d h
  have c : 82+48*d ≤ 8*scale d := by omega
  have z := Nat.mul_le_mul_left (scale d) c
  unfold cutoff width
  have p := scale_pos d
  exact ⟨by positivity,by rw [pow_two, mul_left_comm 8];exact z⟩

theorem outside (g : Estimates d f) (k : ℕ) (h : cutoff d < k) : f k = 0 := by
  apply g.absent
  have e : (cutoff d:ℝ) = scale d * (1+factor d) := by
    unfold cutoff factor
    push_cast
    ring
  rw [← e]
  exact_mod_cast h

def diff (L : ℕ) (f : ℕ → ℕ) (i : ℕ) :=
  ((i:ℝ)+1)*f (i+1) - L*center (col*(((i:ℝ)+1)/L))

theorem envelope_prefix (hd : 64 ≤ d) (g : Estimates d f) {j : ℕ}
    (hj : j ≤ cutoff d) :
    |∑ i ∈ Finset.range j, diff (scale d) f i| ≤ error d := by
  have nn : 0 ≤ factor d := by unfold factor; positivity
  by_cases h : j = 0
  · simp [h];unfold error; positivity
  have a := g.exactCenter j (by omega) (hj.trans (range_cut hd).2)
  rw [weight_eq,colMean,Finset.mul_sum,← Finset.sum_sub_distrib] at a
  exact a.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (by exact_mod_cast hj)) (by positivity)) nn)

theorem abel {E : ℝ} {q : ℕ} (a t : ℕ → ℝ) (mon : Monotone a)
    (nn : ∀ k, 0 ≤ a k) (he : 0 ≤ E)
    (h : ∀ j ≤ q, |∑ i ∈ Finset.range j, t i| ≤ E) :
    |∑ i ∈ Finset.range q, a i * t i| ≤ 2*a (q-1)*E := by
  have r := Finset.sum_range_by_parts a t q
  simp only [smul_eq_mul] at r
  rw [r]
  apply (abs_sub _ _).trans
  have c : |∑ i ∈ Finset.range (q-1), (a (i+1)-a i) *
        ∑ j ∈ Finset.range (i+1), t j| ≤ (a (q-1)-a 0)*E := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [← Finset.sum_range_sub a (q-1),Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have p : 0 ≤ a (i+1)-a i := sub_nonneg.mpr (mon (by omega))
    rw [abs_mul,abs_of_nonneg p]
    exact mul_le_mul_of_nonneg_left (h _ (by have := mem_range.mp hi;omega)) p
  rw [abs_mul,abs_of_nonneg (nn _)]
  linarith only [c,mul_nonneg (nn 0) he,
    mul_le_mul_of_nonneg_left (h q le_rfl) (nn (q-1))]

def empirical (m T : ℕ) (f : ℕ → ℕ) :=
  ∑ i ∈ Finset.range T, ((i:ℝ)+1)^(m+1)*f (i+1)

def expected (m T L : ℕ) :=
  ∑ i ∈ Finset.range T, ((i:ℝ)+1)^m * ((L:ℝ)*center (col*(((i:ℝ)+1)/L)))

theorem power (m : ℕ) (hd : 64 ≤ d) (g : Estimates d f) :
    |empirical m (cutoff d) f - expected m (cutoff d) (scale d)| ≤
      2*(cutoff d:ℝ)^m*error d := by
  let a := fun i : ℕ => ((i:ℝ)+1)^m
  have mon : Monotone a := by
    intro i j hij
    exact pow_le_pow_left₀ (by positivity : (0:ℝ)≤(i:ℝ)+1)
      (show (i:ℝ)+1 ≤ (j:ℝ)+1 by exact_mod_cast Nat.add_le_add_right hij 1) m
  have a₀ : ∀ i, 0 ≤ a i := fun i => by unfold a;positivity
  have e : 0 ≤ error d := by unfold error factor; positivity
  have b := abel (q:=cutoff d) a (diff (scale d) f) mon a₀ e
    (fun _ hj => envelope_prefix hd g hj)
  have z : a (cutoff d - 1) = (cutoff d:ℝ)^m := by
    unfold a
    rw [Nat.cast_sub (range_cut hd).1,Nat.cast_one, sub_add_cancel]
  rw [z] at b
  unfold empirical expected
  rw [← Finset.sum_sub_distrib]
  simp only [a,diff,mul_sub,← mul_assoc] at b
  simp only [pow_succ,← mul_assoc]
  exact b

theorem second (hd : 64 ≤ d) (g : Estimates d f) :
    |empirical 1 (cutoff d) f - expected 1 (cutoff d) (scale d)| ≤
      2*(cutoff d:ℝ)*error d := by simpa only [pow_one] using power 1 hd g

end Moments

namespace Moments

theorem factor_square (h : 64 ≤ d) : (82+48*d)^2 ≤ 2^d := by
  induction d,h using Nat.le_induction with
  | base => norm_num
  | succ d h ih =>
    rw [pow_succ 2 d]
    nlinarith

theorem low_mass (hd : 64 ≤ d) (g : Estimates d f) {j : ℕ}
    (hj : 2^d ≤ j) (hi : j ≤ width d) : weight j f ≤ 2*scale d*j := by
  have hp : 0 < j := lt_of_lt_of_le (by positivity) hj
  have e := (abs_le.mp (g.exactCenter j hp hi)).2
  have hs := (factor_square hd).trans hj
  have a : factor d ≤ √(j:ℝ) := by
    have b : (82+48*(d:ℝ))^2 ≤ (j:ℝ) := by exact_mod_cast hs
    have v := Real.sqrt_le_sqrt b
    rw [Real.sqrt_sq (by positivity)] at v
    unfold factor
    linarith
  have m : colMean (scale d) j ≤ (j:ℝ) := colMean_le (scale_pos d) j
  have b := mul_le_mul_of_nonneg_left a
    (show (0:ℝ) ≤ scale d * √(j:ℝ) by positivity)
  rw [mul_assoc (scale d:ℝ) (√(j:ℝ)) (√(j:ℝ)),Real.mul_self_sqrt (by positivity)] at b
  have u : (weight j f:ℝ) ≤ 2*scale d*j := by
    linarith only [b,e,mul_le_mul_of_nonneg_left m (Nat.cast_nonneg (α:=ℝ) (scale d))]
  exact_mod_cast u

theorem small_power_error (hd : 64 ≤ d) {m : ℕ} (hm : m ≤ 3) :
    (2:ℝ)^d * (2*(cutoff d:ℝ)^m*error d) ≤ 2*(scale d:ℝ)^(m+2) := by
  let X := (2:ℝ)^d
  let H := 82+48*(d:ℝ)
  have x : 1 ≤ X := one_le_pow₀ (by norm_num)
  have a : 1 ≤ H := by unfold H; linarith [Nat.cast_nonneg (α:=ℝ) d]
  have p : 0 < H := by linarith only [a]
  have q : 0 < X := by linarith only [x]
  have b : H^2 ≤ X := by unfold H X; exact_mod_cast factor_square hd
  have v : H^(m+2) ≤ X^3 := by
    refine (pow_le_pow_right₀ a (by omega : m+2 ≤ 6)).trans ?_
    rw [show (6:ℕ)=2*3 by decide,pow_mul]
    exact pow_le_pow_left₀ (by positivity) b 3

  let S := (scale d:ℝ)
  have sp : 0 < S := by unfold S;exact_mod_cast scale_pos d
  have se : X^8 ≤ S := by
    unfold S X
    have e := scale_low d
    rw [mul_comm 8 d,pow_mul] at e
    exact_mod_cast e
  have te : (cutoff d:ℝ) = S*H := by unfold cutoff H S;push_cast;rfl
  have u : √(cutoff d:ℝ) ≤ √S*H := by
    rw [te,Real.sqrt_mul sp.le]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_left p.le |>.mpr
      (le_self_pow₀ a (by decide))) (sqrt_nonneg _)
  have w : factor d ≤ H := by unfold factor H; linarith
  have y : error d ≤ S*(√S*H)*H := by
    unfold error
    exact mul_le_mul (mul_le_mul_of_nonneg_left u sp.le) w
      (by unfold factor; positivity) (by positivity)
  have xy : X^4*√S ≤ S := by
    have z : X^4 ≤ √S := by
      rw [Real.le_sqrt (by positivity) sp.le,← pow_mul]
      exact se
    exact (mul_le_mul_of_nonneg_right z (sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt sp.le)
  rw [te]
  change X * _ ≤ 2*S^(m+2)
  calc
    _ ≤ X * (2*(S*H)^m*(S*(√S*H)*H)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left y (by positivity)) q.le
    _ = 2*S^m*S*√S*X * H^(m+2) := by rw [mul_pow,pow_add]; ring
    _ ≤ 2*S^m*S*√S*X * X^3 := mul_le_mul_of_nonneg_left v (by positivity)
    _ = 2*S^m*S*(X^4*√S) := by ring
    _ ≤ 2*S^m*S*S := mul_le_mul_of_nonneg_left xy (by positivity)
    _ = _ := by rw [pow_add];ring

theorem relative (hd : 64 ≤ d) (g : Estimates d f) {m : ℕ} (hm : m ≤ 3) :
    (2:ℝ)^d * |empirical m (cutoff d) f - expected m (cutoff d) (scale d)| ≤
      2*(scale d:ℝ)^(m+2) :=
  (mul_le_mul_of_nonneg_left (power m hd g) (by positivity)).trans (small_power_error hd hm)

end Moments

namespace Moments

theorem decay {u : ℝ} (h : 0 < u) {m : ℕ} (hm : m ≤ 3) :
    u^m * center u ≤ 2 * 12^m * exp (-(u/4)) := by
  have a := add_one_le_exp (u/2)
  have b := exp_le_one_iff.mpr (by linarith : -u/2 ≤ 0)
  have c : center u ≤ 2 * exp (-u/2) := by
    have z := exp_lt_one_iff.mpr (neg_neg_of_pos h)
    apply (div_le_iff₀ (by linarith : 0 < 1-exp (-u))).mpr
    have j := mul_le_mul_of_nonneg_right (show u ≤ 2*(exp (u/2)-exp (-u/2)) by
      linarith only [a,b]) (exp_pos (-u)).le
    rw [mul_assoc 2,sub_mul,← exp_add,show u/2+ -u = -u/2 by ring] at j
    linarith only [j]
  have t : (u/12)^m ≤ exp (u/4) := by
    have e := add_one_le_exp (u/12)
    apply le_trans (pow_le_pow_left₀ (by positivity) (show u/12 ≤ exp (u/12) by linarith) m)
    have z := pow_le_pow_right₀ (by linarith : 1 ≤ exp (u/12)) hm
    rw [← exp_nat_mul _ 3] at z
    norm_num at z
    rwa [show u/4 = 3*(u/12) by ring]
  rw [div_pow,div_le_iff₀ (by positivity)] at t
  have w := mul_le_mul t c (center_bounds h).1 (by positivity)
  rw [show -(u/4) = u/4 + (-u/2) by ring,exp_add]
  linarith only [w]

theorem single_upper (T : ℕ) (hL : 0 < L) {m : ℕ} (hm : m ≤ 3) :
    (∑ i ∈ Finset.range T, ((i:ℝ)+1)^m * ((L:ℝ)*center (((i:ℝ)+1)/L))) ≤ 8*12^m*(L:ℝ)^(m+2) := by
  have hp : (0:ℝ) < L := by positivity
  let c := (L:ℝ)^(m+1)*(2*12^m)
  have y : 0 ≤ c := by unfold c; positivity
  let q := fun i : ℕ => exp (-(((i:ℝ)+1)/(4*L)))
  have a : ∑ i ∈ Finset.range T, q i ≤ (4:ℝ)*L := by
    have z := geom_identity (4*L) T
    have e : (∑ i : Fin T, exp (-freq (4*L) i)) = ∑ i ∈ Finset.range T, q i := by
      rw [← Fin.sum_univ_eq_sum_range]
      simp [freq,part,q]
    rw [e] at z
    push_cast at z
    have nn : 0 ≤ ∑ i ∈ Finset.range T, q i :=
      Finset.sum_nonneg fun i _ => (exp_pos _).le
    have t := mul_le_mul_of_nonneg_right (add_one_le_exp (1/(4*L:ℝ))) nn
    have w : 1/(4*L:ℝ)*(∑ i ∈ Finset.range T, q i) ≤ 1 := by
      linarith only [z,t,exp_pos (-((T:ℝ)/(4*L)))]
    rwa [one_div,inv_mul_le_iff₀ (by positivity : (0:ℝ)<4*L),mul_one] at w
  calc
    _ ≤ ∑ i ∈ Finset.range T,c*q i := by
      apply Finset.sum_le_sum
      intro i _
      have u := decay (by positivity : (0:ℝ)<((i:ℝ)+1)/L) hm
      rw [div_div, mul_comm (L:ℝ) 4] at u
      have v := mul_le_mul_of_nonneg_left u (show (0:ℝ) ≤ (L:ℝ)^(m+1) by positivity)
      rw [div_pow,← mul_assoc,pow_succ, mul_right_comm _ (L:ℝ),
        mul_div_cancel₀ _ (by positivity)] at v
      unfold c q
      rw [pow_succ]
      linarith only [v]
    _ ≤ c*(4*L) := by rw [← Finset.mul_sum];exact mul_le_mul_of_nonneg_left a y
    _ = _ := by unfold c; rw [pow_add,pow_succ];ring

theorem expected_upper (T : ℕ) (hL : 0 < L) (w : col ∣ L) {m : ℕ} (hm : m ≤ 3) :
    (col:ℝ)^(m+1) * expected m T L ≤ 8*12^m*(L:ℝ)^(m+2) := by
  obtain ⟨K,rfl⟩ := w
  have cp : (0:ℝ) < col := by exact_mod_cast col_pos
  have kp : 0 < K := Nat.pos_of_mul_pos_left hL
  have kr : (0:ℝ) < K := by exact_mod_cast kp
  have e : expected m T (col*K) = col * ∑ i ∈ Finset.range T,
      ((i:ℝ)+1)^m * ((K:ℝ)*center (((i:ℝ)+1)/K)) := by
    unfold expected
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [show (col:ℝ)*(((i:ℝ)+1)/((col*K:ℕ):ℝ)) = ((i:ℝ)+1)/K by push_cast; field_simp; ring]
    push_cast
    ring
  rw [e]
  have a := mul_le_mul_of_nonneg_left (single_upper T kp hm) (pow_pos cp (m+2)).le
  push_cast
  rw [mul_pow]
  refine le_trans (le_of_eq ?_) (a.trans (le_of_eq ?_)) <;> ring

theorem moment_bound (hd : 64 ≤ d) (g : Estimates d f) {m : ℕ} (hm : m ≤ 3) :
    (col:ℝ)^(m+1) * empirical m (cutoff d) f ≤ (8*12^m+2)*(scale d:ℝ)^(m+2) := by
  have a := relative hd g hm
  have c : (col:ℝ)^(m+1) ≤ 2^d :=
    (pow_le_pow_right₀ col_one (by omega : m+1 ≤ 4)).trans (by exact_mod_cast col_small (col_wide g.wide))
  have v := (mul_le_mul_of_nonneg_right c (abs_nonneg _)).trans a
  have p := expected_upper (cutoff d) (scale_pos d) g.whole hm
  have cp : (0:ℝ) ≤ col^(m+1) := by positivity
  linarith only [v,p,mul_le_mul_of_nonneg_left (le_abs_self
    (empirical m (cutoff d) f - expected m (cutoff d) (scale d))) cp]

end Moments

namespace Moments

theorem full_weight (hf : Profile n f) (g : Estimates d f) : weight (cutoff d) f = n := by
  have eq := hf.2.2
  unfold weight at *
  rcases le_total n (cutoff d) with hn|hn
  · rw [Divisor.extend _ hn (by intro i hi;rw [hf.2.1 i hi,mul_zero])]
    exact eq
  · rw [Divisor.extend _ hn (by intro i hi;rw [outside g i hi,mul_zero])] at eq
    exact eq

theorem high_floor (S : Sampling d n M) (hf : Profile n f) (g : Estimates d f)
    {j : ℕ} (hj : 128*(col*j) ≤ scale d) :
    (scale d:ℝ)^3 ≤ 4096*(col:ℝ)^2*(empirical 1 (cutoff d) f - empirical 1 j f) := by
  obtain ⟨K,eK⟩ := g.whole
  let r := K/128
  have cp := col_pos
  have hr : 2^d ≤ r := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<128)).mpr
    apply Nat.le_of_mul_le_mul_left _ cp
    rw [← eK]
    refine le_trans ?_ (scale_low d)
    refine (Nat.mul_le_mul_right _ S.col_le).trans ?_
    rw [show 128 = 2^7 by decide,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by have := S.big; omega)
  have rk : r ≤ K := Nat.div_le_self K 128
  have kl : K ≤ scale d := by rw [eK]; exact Nat.le_mul_of_pos_left _ cp
  have rl : r ≤ cutoff d :=
    (rk.trans kl).trans (Nat.le_mul_of_pos_right _ (by omega : 0<82+48*d))
  have low := low_mass S.big g hr (rl.trans (range_cut S.big).2)
  have l : 128*r ≤ K := Nat.mul_div_le _ _
  have small : 64*(col*weight r f) ≤ scale d^2 := by
    have a := Nat.mul_le_mul_left (64*col) low
    have b := Nat.mul_le_mul_left (col*scale d) l
    calc 64*(col*weight r f) ≤ col*scale d*(128*r) := by linarith only [a]
      _ ≤ col*scale d*K := b
      _ = scale d*(col*K) := by ring
      _ = _ := by rw [← eK,sq]
  have full := full_weight hf g
  have hq : scale d^2 + 32*(col*weight r f) ≤ 32*(col*weight (cutoff d) f) := by
    have w : scale d^2 ≤ 16*(col*n) := S.banded.1
    rw [full]
    omega
  have q : (scale d:ℝ)^2 + 32*(col*weight r f) ≤ 32*((col:ℝ)*weight (cutoff d) f) := by
    exact_mod_cast hq
  have v : (K:ℝ)*(weight (cutoff d) f - (weight r f:ℝ)) ≤
      128*(empirical 1 (cutoff d) f - empirical 1 r f) := by
    rw [weight_eq,weight_eq]
    unfold empirical
    rw [← Finset.sum_range_add_sum_Ico _ rl, add_sub_cancel_left,
        ← Finset.sum_range_add_sum_Ico (fun i : ℕ => ((i:ℝ)+1)^(1+1)*f (i+1)) rl,
        add_sub_cancel_left,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have a : (K:ℝ) ≤ 128*((i:ℝ)+1) := by
      have b := (Finset.mem_Ico.mp hi).1
      have e : K < (i+1)*128 := (Nat.div_lt_iff_lt_mul (by decide : 0<128)).mp
        (show r < i+1 by omega)
      exact_mod_cast (show K ≤ 128*(i+1) by omega)
    rw [show (1:ℕ)+1=2 by decide,pow_two]
    linarith only [mul_le_mul_of_nonneg_right a (by positivity :
      (0:ℝ) ≤ ((i:ℝ)+1)*f (i+1))]
  have b : empirical 1 j f ≤ empirical 1 r f := by
    have w : j ≤ r := by
      refine (Nat.le_div_iff_mul_le (by decide : 0<128)).mpr (Nat.le_of_mul_le_mul_left ?_ cp)
      rw [← eK]
      linarith only [hj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono w) (by intros; positivity)
  have eR : (scale d:ℝ) = col*K := by exact_mod_cast eK
  have cr : (0:ℝ) ≤ col := Nat.cast_nonneg _
  have x := mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α:=ℝ) (scale d))
  have y := mul_le_mul_of_nonneg_left (v.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left b _) (by norm_num))) (sq_nonneg (col:ℝ))
  calc (scale d:ℝ)^3 ≤ (scale d:ℝ)*(32*(col:ℝ))*(weight (cutoff d) f - (weight r f:ℝ)) := by
        linarith only [x]
    _ = 32*((col:ℝ)^2*(K*(weight (cutoff d) f - (weight r f:ℝ)))) := by rw [eR]; ring
    _ ≤ _ := by linarith only [y]

end Moments

end Contour.Tilt
