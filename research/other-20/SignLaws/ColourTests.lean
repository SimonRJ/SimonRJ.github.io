import AllFlexColumns
import AllMomentArc
import AllScaleArc
import AllAngle

/-!
# The tests for one colour

The tests of a single partition are used here at a degree `n` that need not be the size of
the partition: in several colours the sizes vary, and `n` is the mean size. Only the support
and the bounds for single cycle lengths replace the exact size.
-/
noncomputable section
open Real Finset Filter Topology
namespace SignLaws.Colours
open OPAC038 OPAC038.Tilt OPAC038.Tilt.ExactDegree OPAC038.Singletons Chord

/-- One colour passes all tests at the degree `n`. -/
structure Fit (n : ℕ) (f : ℕ → ℕ) : Prop where
  zero : f 0 = 0
  tests : rejected n f = false
  long : exceptions amplified n f = false
  cap : ∀ k : ℕ, (k:ℝ)*f k ≤ 3*lengthScale n*log (n:ℝ)
  low : ∀ k : ℕ, k ≤ 4*10^10 → (k:ℝ)*f k ≤ lengthScale n*log (n:ℝ)/10^6

variable {n : ℕ} {f : ℕ → ℕ}

theorem log_large (B : ℝ) : ∀ᶠ n : ℕ in atTop, B ≤ log (n:ℝ) :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop B)

theorem room (B : ℝ) : ∀ᶠ n : ℕ in atTop, B*(lengthScale n*log (n:ℝ)) ≤ n := by
  filter_upwards [log_ninth (show 0 < 2*(|B|+1) by positivity),log_large 1,
    eventually_ge_atTop 1] with n h l hn
  have a : 1 ≤ 2*(|B|+1)*log (n:ℝ) := by nlinarith [abs_nonneg B]
  have b := (le_self_pow₀ a (by decide : 9 ≠ 0)).trans h
  have c := length_upper (by omega : 0 < n)
  have s := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)
  have s0 := Real.sqrt_nonneg (n:ℝ)
  have L0 : (0:ℝ) ≤ lengthScale n := Nat.cast_nonneg _
  have d : 4*(|B|+1)*log (n:ℝ)*√(n:ℝ) ≤ √(n:ℝ)*√(n:ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) s0
  have e : B*(lengthScale n*log (n:ℝ)) ≤ |B| * (lengthScale n*log (n:ℝ)) :=
    mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)
  have g : (lengthScale n:ℝ)*(|B| * log (n:ℝ)) ≤ 2*√(n:ℝ)*(|B| * log (n:ℝ)) :=
    mul_le_mul_of_nonneg_right c (by positivity)
  nlinarith [mul_nonneg (mul_nonneg (abs_nonneg B) (by linarith : 0 ≤ log (n:ℝ))) s0,
    mul_nonneg (by linarith : 0 ≤ log (n:ℝ)) s0]

theorem support : ∀ᶠ n : ℕ in atTop, ∀ f, Fit n f → ∀ k, n < k → f k = 0 := by
  filter_upwards [room 3] with n h f hf k hk
  by_contra c
  have c1 : (1:ℝ) ≤ f k := by exact_mod_cast Nat.pos_of_ne_zero c
  have a := hf.cap k
  have b : (k:ℝ) ≤ k*f k := le_mul_of_one_le_right (Nat.cast_nonneg _) c1
  have d : (n:ℝ) < k := by exact_mod_cast hk
  linarith

theorem weight_stop {j : ℕ} (h : n ≤ j) (s : ∀ k, n < k → f k = 0) : weight j f = weight n f := by
  induction j,h using Nat.le_induction with
  | base => rfl
  | succ j h ih =>
    change weight j f + (j+1)*f (j+1) = _
    rw [ih,s _ (by omega),mul_zero,add_zero]

/-- The prefix weights stay close to the Boltzmann means. -/
theorem prefixes : ∀ᶠ n : ℕ in atTop, ∀ f, Fit n f → ∀ j : ℕ,
    |(weight j f : ℝ) - lengthScale n * partialMean (lengthScale n) j| ≤
      (lengthScale n:ℝ)*√(j:ℝ)*(3*log (n:ℝ)+4) := by
  filter_upwards [long_prefix,support,log_large (10^6),eventually_ge_atTop (4*10^10)]
    with n long sup big hn f hf j
  have L0 : (0:ℝ) ≤ lengthScale n := Nat.cast_nonneg _
  have np : 0 < n := by omega
  have base (j : ℕ) (hj : j ≤ n) :
      |(weight j f : ℝ) - lengthScale n * partialMean (lengthScale n) j| ≤
        (lengthScale n:ℝ)*√(j:ℝ)*(3*log (n:ℝ)) := by
    rcases le_total j (4*10^10) with h | h
    · exact short_prefix h big hf.low np
    · exact long f hf.long j h hj
  rcases le_total j n with h | h
  · refine (base j h).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  · have a := base n le_rfl
    rw [weight_stop h (sup f hf)]
    have lp := length_positive np
    have pm (i : ℕ) : 0 ≤ partialMean (lengthScale n) i :=
      sum_nonneg fun k _ => (center_bounds (by positivity)).1
    have up := Sweep.mean_upper lp j
    have mono : partialMean (lengthScale n) n ≤ partialMean (lengthScale n) j :=
      sum_le_sum_of_subset_of_nonneg (range_mono h)
        fun k _ _ => (center_bounds (by positivity)).1
    have sj : √(n:ℝ) ≤ √(j:ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast h)
    have lu : (lengthScale n:ℝ) ≤ 2*√(j:ℝ) := by linarith [length_upper np]
    have x : (lengthScale n:ℝ)*(partialMean (lengthScale n) j - partialMean (lengthScale n) n) ≤
        (lengthScale n:ℝ)*(√(j:ℝ)*4) :=
      mul_le_mul_of_nonneg_left (by linarith [pm n]) L0
    have y : (lengthScale n:ℝ)*√(n:ℝ)*(3*log (n:ℝ)) ≤ (lengthScale n:ℝ)*√(j:ℝ)*(3*log (n:ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sj L0) (by linarith)
    have z : 0 ≤ (lengthScale n:ℝ)*(partialMean (lengthScale n) j - partialMean (lengthScale n) n) :=
      mul_nonneg L0 (by linarith)
    rw [abs_le] at a ⊢
    constructor <;> linarith [a.1,a.2]

/-- The logarithm of the degree against the exponent of the scale. -/
theorem log_factor : ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, (lengthScale n:ℝ) ≤ (2:ℝ)^(8*d+d/100) →
    3*log (n:ℝ)+4 ≤ 81+48*(d:ℝ) ∧ 2*budget (Index (Family n) n) ≤ (2:ℝ)^d*amp^2 := by
  filter_upwards [tests_budget,log_large (10^12),eventually_gt_atTop (0:ℕ)] with n b g hn
  intro d a
  have h : 3*log (n:ℝ)+4 ≤ 81+48*(d:ℝ) := by
    have b : √(n:ℝ) ≤ 2*(2:ℝ)^(8*d+d/100) := by linarith only [length_lower n,a]
    have c := Real.log_le_log (by positivity) b
    rw [Real.log_sqrt (by positivity),Real.log_mul (by norm_num) (by positivity),
      Real.log_pow] at c
    have l : log 2 ≤ 7/8 := by
      have h := Real.log_le_sub_one_of_pos (show 0 < √(2:ℝ) by positivity)
      rw [Real.log_sqrt (by norm_num)] at h
      have v : √(2:ℝ) ≤ 23/16 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
      linarith only [h,v]
    have t : ((8*d+d/100:ℕ):ℝ) ≤ 9*(d:ℝ) := by
      exact_mod_cast (show 8*d+d/100 ≤ 9*d by omega)
    have u := mul_le_mul t l (Real.log_nonneg (by norm_num)) (by positivity)
    linarith only [l,c,u,Nat.cast_nonneg (α:=ℝ) d]
  refine ⟨h,?_⟩
  have hd : 64 ≤ d := by
    exact_mod_cast (show (64:ℝ) ≤ d by linarith only [h,g])
  have v : (82+48*(d:ℝ))^2 ≤ (2:ℝ)^d := by
    exact_mod_cast Tilt.Moments.factor_square hd
  have c : (10:ℝ)^12 ≤ 82+48*(d:ℝ) := by linarith only [h,g]
  have p := mul_le_mul_of_nonneg_right c (by positivity : (0:ℝ) ≤ 82+48*(d:ℝ))
  have q := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) Tilt.amp_floor 2)
    (by positivity : (0:ℝ) ≤ 2^d)
  linarith only [b,h,g,p,v,q]

theorem angular : ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, (lengthScale n:ℝ) ≤ (2:ℝ)^(8*d+d/100) →
    ∀ f, rejected n f = false → ∀ (z : Chord.Circle) (s : ℕ), 2^d ≤ s → s ≤ lengthScale n →
    amp*lengthScale n*(level s z.val)^2 ≤ 131072 *
      ∑ k ∈ Finset.Ico (2*s) (4*s), (f k:ℝ)*(D z.val k)^2 := by
  filter_upwards [log_factor,length_room] with n b room
  intro d e f ok z s lo hi
  have hs : 0 < s := lt_of_lt_of_le (by positivity) lo
  have enough := (b d e).2.trans (mul_le_mul_of_nonneg_right
    (show (2:ℝ)^d ≤ s by exact_mod_cast lo) (sq_nonneg amp))
  obtain ⟨j,hj,hb,hc⟩ := detect z s hi
  have t := bag_mass_padded (hs.trans_le hi) room j f (clean f ok).2 (chord_cover n) hb enough
  have sub : bag (lengthScale n) j ⊆ Finset.Ico (2*s) (4*s) := by
    intro k hk
    rw [← hj]
    exact mem_Ico.mpr (bag_mem _ _ hk)
  have step : (∑ k ∈ bag (lengthScale n) j, (k:ℝ)*f k)*(level s z.val)^2 ≤
      (4*(s:ℝ)*128^2) * ∑ k ∈ Finset.Ico (2*s) (4*s), (f k:ℝ)*(D z.val k)^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)) (by positivity))
    rw [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have q : (k:ℝ) ≤ 4*s := by exact_mod_cast (mem_Ico.mp (sub hk)).2.le
    have u : 0 ≤ level s z.val := le_min zero_le_one (by positivity)
    have v := pow_le_pow_left₀ u
      (show level s z.val ≤ 128 * D z.val k by linarith only [hc k hk]) 2
    have a := mul_le_mul q v (sq_nonneg _) (by positivity)
    linarith only [mul_le_mul_of_nonneg_right a (by positivity : (0:ℝ)≤f k)]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<s)
  linarith only [step,mul_le_mul_of_nonneg_right t (sq_nonneg (level s z.val))]

/-- The scalar conditions of the arc estimate for heights below the usual range. -/
theorem arc_compare {M t c : ℝ} (hM : 0 < M) (hc : 1 ≤ c) (h : 4 ≤ M^((1:ℝ)/3))
    {K m H : ℕ} (k : 8*c*(m:ℝ)*M^((2:ℝ)/3) ≤ (K:ℝ))
    (s : 8*(1+16*(H:ℝ)^2)^m ≤ M^((1:ℝ)/3))
    (a : M^(-(2:ℝ)/3)/(2*c) ≤ t) (b : t ≤ 2*M^(-(1:ℝ)/3)) :
    let q := exp (-t)
    0 ≤ q ∧ q < 1 ∧ 2*(m:ℝ) ≤ (K:ℝ)*(1-q) ∧ (1+16*(H:ℝ)^2)^m ≤ q/(1-q)^2 := by
  intro q
  have c0 : 0 < c := by linarith
  have mp : 0 < M^((2:ℝ)/3) := by positivity
  have lo : 1 ≤ 2*c*t*M^((2:ℝ)/3) := by
    rw [neg_div,Real.rpow_neg hM.le,inv_eq_one_div,div_div,
      div_le_iff₀ (mul_pos mp (by linarith))] at a
    linarith only [a]
  have hi : t*M^((1:ℝ)/3) ≤ 2 := by
    rw [neg_div,Real.rpow_neg hM.le,← div_eq_mul_inv] at b
    exact (le_div_iff₀ (by positivity)).mp b
  have tp : 0 < t := lt_of_lt_of_le (by positivity) a
  have th : t ≤ 1/2 := by
    linarith only [hi,mul_le_mul_of_nonneg_left h tp.le]
  have qp : 1/2 ≤ q := by unfold q; linarith only [th,add_one_le_exp (-t)]
  have ql : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr tp)
  have small : 1-q ≤ t := by unfold q; linarith only [add_one_le_exp (-t)]
  have u : t/2 ≤ 1-q := by
    have i := mul_le_mul_of_nonneg_left (add_one_le_exp t) (exp_pos (-t)).le
    rw [← Real.exp_add,neg_add_cancel,exp_zero] at i
    change q*(t+1) ≤ 1 at i
    linarith only [i,mul_le_mul_of_nonneg_right qp tp.le]
  refine ⟨by linarith only [qp],ql,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α:=ℝ) m),
      mul_le_mul_of_nonneg_right k tp.le,
      mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) K)]
  · rw [le_div_iff₀ (by have : 0 < 1-q := sub_pos.mpr ql; positivity)]
    have y := pow_le_pow_left₀ (sub_nonneg.mpr ql.le) small 2
    have z : (1-q)^2 ≤ t := y.trans (by nlinarith only [th,tp])
    have w := mul_le_mul s z (sq_nonneg _) (by positivity)
    linarith only [w,hi,qp]

/-- The sharp arc estimate for one colour in a longer range of heights. -/
theorem arc (c : ℕ) (hc : 0 < c) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ f, rejected n f = false →
    ∀ t : ℝ, (√(n:ℝ))^(-(2:ℝ)/3)/(2*c) ≤ t → t ≤ 2*(√(n:ℝ))^(-(1:ℝ)/3) →
    ∀ z : Arc.C, (1-ε)*Kernel.gain z (exp (-t)) * (lengthScale n:ℝ) ≤
      Comparison.chargeSum z (exp (-t)) f (lowEnd n) := by
  obtain ⟨m,h⟩ := exists_nat_gt (max (100:ℝ) (50/ε))
  have hm : 100 ≤ m := by exact_mod_cast (le_max_left _ _).trans h.le
  have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have e : 50/(m:ℝ) ≤ ε := (div_le_iff₀ mp).mpr (by
    rw [mul_comm]
    exact (div_le_iff₀ hε).mp ((le_max_right _ _).trans h.le))
  have u := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp Limit.grow_sqrt
  filter_upwards [tests_budget,arc_conditions m (64007+4*4200),low_orders (c*m),trim_power m,
    u.eventually (eventually_ge_atTop 4)] with n hb hc' lw tr big
  obtain ⟨hl,mh,hk,kn,mk,room,-⟩ := hc'
  intro f ok t lo hi z
  have np : 0 < √(n:ℝ) := Real.sqrt_pos.mpr (by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [lengthScale] at hl
    · exact_mod_cast hn)
  obtain ⟨p,q,c',d⟩ := arc_compare np (by exact_mod_cast hc : (1:ℝ) ≤ c) big
    (le_trans (le_of_eq (by push_cast; ring)) lw.2.2) tr lo hi
  have r := (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 16*(m:ℝ)^2)).trans room
  have g := AllMoment.sharp z hl hm mh hk kn mk p q c' d r
    (arc_pass (mh.trans (hk.trans kn)) f ok)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sub_le_sub_left e 1)
    (Comparison.gain_nonneg z p)) (Nat.cast_nonneg _)).trans g

/-- The mass of one chord bag above its two smallest members. -/
theorem clipped {J : Type} [Fintype J] {L n : ℕ} {a : J → Fin n → ℝ} {f : ℕ → ℕ}
    (h : 0 < L) (size : 4*L ≤ n) (j : Ix L) (pass : passes L (family a) f)
    (cov : ∀ j, ∃ i, a i = weights L n j) {s : ℕ} (hs : j.1.val = s)
    (hb : s ≤ 2*(bag L j).card) (big : 2^20*(2+slack J n) ≤ (s:ℝ))
    (sup : ∀ k, n < k → f k = 0) :
    (s:ℝ)*amp*L ≤ 4*∑ k ∈ (bag L j).filter (fun k => 2*s+2 ≤ k), (k:ℝ)*f k := by
  obtain ⟨hb₀,hb₁⟩ := angle_test_budget s big
  have b := bag_mass_padded h size j f pass cov hb hb₀
  have cap (k : ℕ) : (k:ℝ)*f k ≤ (L:ℝ)*(1+slack J n) := by
    by_cases t : 0 < k ∧ k ≤ n
    · let i : Fin n := ⟨k-1,by omega⟩
      have hi : part i = k := by unfold part i; simp;omega
      have b := (abs_le.mp (spike_pass pass i)).2
      unfold fluct at b
      have e : (0:ℝ)<L := by positivity
      have v : freq L i * f (part i) ≤ 1 + slack J n := by
        linarith only [b,(center_bounds (freq_pos h i)).2]
      rw [freq,hi,div_mul_eq_mul_div,div_le_iff₀ e,mul_comm (1+slack J n)] at v
      exact v
    have u : (k:ℝ)*f k = 0 := by
      by_cases hk : k = 0
      · simp [hk]
      · simp [sup k (by omega)]
    rw [u]
    have := slack_nonnegative J n
    positivity
  have r : (∑ k ∈ (bag L j).filter (fun k => ¬2*s+2 ≤ k), (k:ℝ)*f k) ≤
      2 * ((L:ℝ)*(1+slack J n)) := by
    have incl : (bag L j).filter (fun k => ¬2*s+2 ≤ k) ⊆ Ico (2*s) (2*s+2) := by
      intro k hk
      have y := bag_mem j k (mem_filter.mp hk).1
      have z := (mem_filter.mp hk).2
      rw [hs] at y
      exact mem_Ico.mpr ⟨y.1,by omega⟩
    refine (sum_le_sum_of_subset_of_nonneg incl (by intros;positivity)).trans ?_
    refine (sum_le_sum fun k _ => cap k).trans_eq ?_
    rw [sum_const,Nat.card_Ico,show 2*s+2-2*s = 2 by omega,nsmul_eq_mul]
    norm_num
  have u := sum_filter_add_sum_filter_not (bag L j) (fun k => 2*s+2 ≤ k)
    (fun k => (k:ℝ)*f k)
  linarith only [b,u,r,mul_le_mul_of_nonneg_right hb₁ (Nat.cast_nonneg (α:=ℝ) L)]

theorem angular_clipped {J : Type} [Fintype J] {L n : ℕ} {a : J → Fin n → ℝ} {f : ℕ → ℕ}
    (h : 0 < L) (size : 4*L ≤ n) (pass : passes L (family a) f)
    (cov : ∀ j, ∃ i, a i = weights L n j) (sup : ∀ k, n < k → f k = 0)
    (z : Chord.Circle) (s : ℕ) (hs : 0 < s) (hi : s ≤ L)
    (big : 2^20*(2+slack J n) ≤ (s:ℝ)) :
    amp*L*(level s z.val)^2 ≤ 262144 *
      ∑ k ∈ Ico (2*s+2) (4*s), (Sweep.cycles f k:ℝ)*(D z.val k)^2 := by
  obtain ⟨j,hj,hb,hc⟩ := detect z s hi
  let B := (bag L j).filter (fun k => 2*s+2 ≤ k)
  have t : (s:ℝ)*amp*L ≤ 4*∑ k ∈ B, (k:ℝ)*f k := clipped h size j pass cov hj hb big sup
  have sub : B ⊆ Ico (2*s+2) (4*s) := by
    intro k hk
    have e := bag_mem j k (mem_filter.mp hk).1
    rw [hj] at e
    exact mem_Ico.mpr ⟨(mem_filter.mp hk).2,e.2⟩
  have step : (∑ k ∈ B, (k:ℝ)*f k)*(level s z.val)^2 ≤
      (4*(s:ℝ)*128^2) * ∑ k ∈ Ico (2*s+2) (4*s), (Sweep.cycles f k:ℝ)*(D z.val k)^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)) (by positivity))
    rw [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have q : (k:ℝ) ≤ 4*s := by exact_mod_cast (mem_Ico.mp (sub hk)).2.le
    have u : 0 ≤ level s z.val := le_min zero_le_one (by positivity)
    have v := pow_le_pow_left₀ u
      (show level s z.val ≤ 128 * D z.val k by linarith only [hc k (mem_filter.mp hk).1]) 2
    have b := mul_le_mul q v (sq_nonneg _) (by positivity)
    rw [Sweep.cycles,if_neg (by have := (mem_Ico.mp (sub hk)).1;omega : k ≠ 1)]
    linarith only [mul_le_mul_of_nonneg_right b (by positivity : (0:ℝ)≤f k)]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<s)
  linarith only [step,mul_le_mul_of_nonneg_right t (sq_nonneg (level s z.val))]

/-- The angular floor in every band, relative to the scale of the colour. -/
theorem bands : ∀ᶠ n : ℕ in atTop, ∀ f, Fit n f →
    ∀ y : ℝ, (√(n:ℝ))^((1:ℝ)/3) ≤ y → y ≤ √(n:ℝ) → ∀ z : Chord.Circle,
      amp/4194304*lengthScale n*(min 1 (y*‖z.val-1‖))^2 ≤
        ∑ k ∈ bandZone n y, (Sweep.cycles f k:ℝ)*(D z.val k)^2 := by
  filter_upwards [angle_room,length_room,eventually_gt_atTop (0:ℕ),support,
    scale_bounds (ι:=Family) 4200 tests_card] with n hroom hlen hn sup tiny
  intro f hf y hy uy z
  let s := ⌊y/2⌋₊
  have large := (hroom (Family n) tiny.2.2.1).trans hy
  have sp := slack_nonnegative (Family n) n
  have yp : 0 < y := by linarith only [large,sp]
  have a₁ : (s:ℝ) ≤ y/2 := Nat.floor_le (by positivity)
  have a₂ : y/2 < (s:ℝ)+1 := Nat.lt_floor_add_one _
  have b : y ≤ 4*(s:ℝ) := by linarith only [a₂,large,sp]
  have hs : 0 < s := by exact_mod_cast (by linarith only [b,yp] : (0:ℝ) < s)
  have big : 2^20*(2+slack (Family n) n) ≤ (s:ℝ) := by linarith only [large,sp,b]
  have hi : s ≤ lengthScale n := by
    exact_mod_cast (by linarith only [a₁,uy,length_lower n] : (s:ℝ) ≤ lengthScale n)
  have core := angular_clipped (length_positive hn) hlen (clean f hf.tests).2 (chord_cover n)
    (sup f hf) z s hs hi big
  have incl : Ico (2*s+2) (4*s) ⊆ bandZone n y := by
    intro k hk
    obtain ⟨u,v⟩ := mem_Ico.mp hk
    have u' : 2*(s:ℝ)+2 ≤ k := by exact_mod_cast u
    have v' : (k:ℝ) < 4*s := by exact_mod_cast v
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
      by linarith only [a₂,u'],by linarith only [a₁,v']⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg incl (by intros;positivity))
  have q := mul_le_mul_of_nonneg_left (level_compare z yp.le b)
    (mul_nonneg amp_pos.le (Nat.cast_nonneg (α:=ℝ) (lengthScale n)))
  linarith only [core,q]

end SignLaws.Colours
