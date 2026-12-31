import Contour.CofinalProducts

noncomputable section
open Real Finset
namespace Contour.Tilt
open OPAC038 OPAC038.Tilt
variable [Setup]
open Sweep Growth

/-!
Explicit saddle heights for the geometric multiplicities. The cutoff below
is deliberately conservative so that the height ordering has a large margin.
-/
namespace Saddle

variable {u n M R b l L : ℕ} {t : List ℕ}

def threshold : ℕ := onset
def startBlock (M : ℕ) := 2 ^ firstIndex M
def T (M : ℕ) := log (rt M)
def cube (M : ℕ) := (T M)^((1:ℝ)/3)
def delta (M L l : ℕ) : ℝ :=
  if l = 0 then 0 else (rt M)^(-(2:ℝ)/3 + (l:ℝ)/(3*(L+1)))
def centre (M R b : ℕ) :=
  log (1+(b:ℝ)/R) / (alpha * (b / √(rt M))) - R / √(rt M)
def rawHeight (M L l R b : ℕ) :=
  √(rt M) / delta M L l * centre M R b
def height (M L l R b : ℕ) := ⌊rawHeight M L l R b + 1/2⌋₊

end Saddle

namespace Saddle
variable {u n M R b l L : ℕ} {t : List ℕ}

theorem initial (h : threshold ≤ u) : onset ≤ u := h

theorem large (h : threshold ≤ u) (S : Sampling (index u) n M) :
    (10000:ℝ)^3 ≤ T M := (log_large h S).1

theorem index_T (S : Sampling (index u) n M) : (index u:ℝ) ≤ T M := by
  let j := 8*index u-3
  have b : (2:ℝ)^j ≤ rt M :=
    (show (2:ℝ)^j ≤ M by exact_mod_cast (size_bracket S).1).trans (rt_low M)
  have c : 2*(index u:ℝ) ≤ j := by
    have := S.big
    exact_mod_cast (show 2*index u ≤ j by unfold j;omega)
  have m := log_le_log (by positivity) b
  rw [log_pow] at m
  have a := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
  rw [log_inv] at a
  unfold T
  linarith only [m,c,mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) j)]

/-- The number of colours is small against the logarithm of the scale. -/
theorem col_T (S : Sampling (index u) n M) : 4096*(col:ℝ) ≤ T M :=
  (show 4096*(col:ℝ) ≤ index u by exact_mod_cast col_wide S.wide).trans (index_T S)

theorem col_cube (S : Sampling (index u) n M) : 1024*(col:ℝ) ≤ cube M := by
  have c := col_one
  have a : (1024*(col:ℝ))^4 ≤ T M :=
    (show (1024*(col:ℝ))^4 ≤ index u by exact_mod_cast S.wide).trans (index_T S)
  have t : 0 < T M := lt_of_lt_of_le (by positivity) a
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by unfold cube; positivity)
  rw [cube,← rpow_mul_natCast t.le,show (1:ℝ)/3 * ↑(3:ℕ) = 1 by norm_num,rpow_one]
  exact (pow_le_pow_right₀ (by linarith only [c]) (by decide)).trans a

theorem cube_fine (h : threshold ≤ u) (S : Sampling (index u) n M) :
    1/thin ≤ cube M := by
  have p := thin_pos
  have t : 0 < T M := lt_of_lt_of_le (by positivity) (log_large h S).2
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by unfold cube; positivity)
  rw [cube,← rpow_mul_natCast t.le,show (1:ℝ)/3 * ↑(3:ℕ) = 1 by norm_num,rpow_one]
  exact (log_large h S).2

theorem scale_power (hl : 10000^3 ≤ T M) (pm : 0 < (rt M)) :
    T M ^ 6 ≤ (rt M)^((1:ℝ)/3) := by
  have p : 0 < T M := by linarith
  have w : T M ≤ exp (T M/18) := by
    have g := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ T M/36)
      (show T M/36 ≤ exp (T M/36) by linarith [add_one_le_exp (T M/36)]) 2
    rw [← exp_nat_mul] at g
    norm_num at g
    rw [show 2*(T M/36) = T M/18 by ring] at g
    linarith only [g,mul_le_mul_of_nonneg_right hl p.le,p]
  have v := pow_le_pow_left₀ p.le w 6
  rw [← exp_nat_mul] at v
  rw [rpow_def_of_pos pm]
  rwa [show log (rt M)*(1/3) = ↑(6:ℕ)*(T M/18) by unfold T;push_cast;ring]

theorem cube_facts (hl : 10000^3 ≤ T M) :
    10000 ≤ cube M ∧ cube M ^ 3 = T M ∧ step M * cube M = 1 := by
  have p : 0 < T M := by linarith
  have a : cube M ^3 = T M := by
    rw [cube,← rpow_mul_natCast p.le,show (1:ℝ)/3 * ↑(3:ℕ) = 1 by norm_num,rpow_one]
  have b : 10000 ≤ cube M := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by unfold cube;positivity)
    exact hl.trans a.ge
  refine ⟨b,a,?_⟩
  change T M ^ (-((1:ℝ)/3)) * cube M = 1
  rw [rpow_neg p.le]
  exact inv_mul_cancel₀ (show cube M ≠ 0 by linarith)

theorem log_bound (hl : 10000^3 ≤ T M) : log (2*(T M)^5) ≤ 16*cube M := by
  obtain ⟨a,b,_⟩ := cube_facts hl
  have p : 0 < T M := by linarith
  have q : 0 < cube M := by linarith
  have k : log (T M) = 3*log (cube M) := by
    rw [← b,log_pow];norm_num
  rw [log_mul (by norm_num) (by positivity),log_pow,k]
  push_cast
  linarith only [Real.log_le_self (by norm_num : (0:ℝ) ≤ 2),Real.log_le_self q.le,a]

theorem first_room (h : threshold ≤ u) (S : Sampling (index u) n M) :
    400 ≤ startBlock M ∧
    200*(T M)^5 ≤ (rt M)^((1:ℝ)/3) ∧
    √(rt M) ≤ startBlock M * (2*(T M)^5) := by
  have hl := large h S
  have p : 0 < T M := by linarith
  have big := big_M S
  have m : (1:ℝ) ≤ rt M := by exact_mod_cast rt_le (show 1 ≤ M by omega)
  have a := scale_power hl (by linarith)
  have w := (first_bounds (initial h) S).2.1
  rw [pow_succ] at w
  have v : √(rt M) ≤ startBlock M * (2*(T M)^5) := by
    rw [startBlock,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc]
    exact ((div_lt_iff₀ (by positivity : 0 < T M^5)).mp w).le
  refine ⟨?_,?_,v⟩
  · have b : (rt M)^((1:ℝ)/3) ≤ √(rt M) := by
      rw [sqrt_eq_rpow];exact rpow_le_rpow_of_exponent_le m (by norm_num)
    have low : 800*(T M)^5 ≤ T M^6 := by
      rw [pow_succ,mul_comm (800:ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e := low.trans (a.trans (b.trans v))
    have c : (400:ℝ) ≤ startBlock M := by
      apply le_of_mul_le_mul_right _ (by positivity : 0 < (T M)^5)
      linarith only [e]
    exact_mod_cast c
  · refine le_trans ?_ a
    rw [pow_succ,mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end Saddle

namespace Saddle
variable {u n M R b l L : ℕ} {t : List ℕ}

theorem log_ratio {x : ℝ} (pos : 0 ≤ x) : x/(1+x) ≤ log (1+x) := by
  have a := log_le_sub_one_of_pos (by positivity : (0:ℝ) < (1+x)⁻¹)
  rw [log_inv,← one_div] at a
  have b : x/(1+x)+1/(1+x) = 1 := by rw [← add_div,add_comm,div_self (by positivity)]
  linarith only [a,b]

theorem tail_growth (pos : 0 < step M) (small : step M ≤ 1/400)
    (h : Tail M R t) (p : 0 < R) :
    t.length * (step M/2) ≤ log ((R:ℝ)+t.sum) - log R := by
  induction h with
  | stop m h => simp
  | more m l before rest ih =>
    let j := ⌈step M*m⌉₊
    have a := ih (by omega)
    have b : step M/2 ≤ log (1+step M) := by
      refine le_trans ?_ (log_ratio pos.le)
      exact div_le_div_of_nonneg_left pos.le (by positivity) (by linarith)
    have c : (1+step M)*m ≤ (m:ℝ)+j := by
      unfold j
      linarith only [Nat.le_ceil (step M * m)]
    have d := log_le_log (by positivity) c
    rw [log_mul (by positivity) (by positivity)] at d
    rw [List.length_cons,List.sum_cons]
    push_cast at a ⊢
    rw [← add_assoc (m:ℝ)]
    unfold j at d
    linarith only [a,b,d]

theorem rank_le (g : Recipe M t) :
    (startBlock M:ℝ)+second M+t.sum ≤ √(rt M) := by
  have a := g.upper.real
  apply (Real.le_sqrt (by positivity) (rt_nonneg M)).mpr
  unfold startBlock
  push_cast at a ⊢
  linarith only [a,rt_nonneg M]

theorem length_log (h : threshold ≤ u) (S : Sampling (index u) n M)
    (g : Recipe M t) : (t.length:ℝ)*(step M/2) ≤ 16*cube M := by
  obtain ⟨p,small⟩ := step_small (initial h) S
  obtain ⟨start,_,e⟩ := first_room h S
  let R := startBlock M + second M
  have rp : 0 < R := by unfold R;omega
  have a := tail_growth p small (R:=R) g.follows rp
  have v := large h S
  have c : 0 < T M := by linarith
  have d : (R:ℝ)+t.sum ≤ R*(2*T M^5) := by
    have b := mul_le_mul_of_nonneg_right
      (show (startBlock M:ℝ) ≤ R by exact_mod_cast Nat.le_add_right _ _) (by positivity : 0 ≤ 2*T M^5)
    apply le_trans _ (e.trans b)
    simpa only [R,Nat.cast_add] using rank_le g
  have w := log_le_log (by positivity) d
  rw [log_mul (by positivity) (by positivity)] at w
  linarith only [a,w,log_bound v]

/-- The separation constant includes the distance of the ratio from one. -/
def spread : ℝ := 192 + 20000/slk

theorem spread_ge : 192 ≤ spread := by
  have := slk_pos
  unfold spread
  linarith only [show 0 ≤ 20000/slk by positivity]

theorem separation_wide (h : threshold ≤ u) (S : Sampling (index u) n M)
    (g : Recipe M t) : spread*((t.length:ℝ)+2) ≤ T M := by
  obtain ⟨a,b,c⟩ := cube_facts (large h S)
  have f := cube_fine h S
  have p := slk_pos
  have v := mul_le_mul_of_nonneg_right (length_log h S g) (by linarith : 0 ≤ cube M)
  have w' := mul_le_mul_of_nonneg_left c.ge (Nat.cast_nonneg (α:=ℝ) t.length)
  have q := mul_le_mul_of_nonneg_right a (sq_nonneg (cube M))
  have l : (t.length:ℝ)+2 ≤ 33*cube M^2 := by
    linarith only [v,w',pow_le_pow_left₀ (by norm_num) a 2]
  have k : spread*33 ≤ cube M := by
    have x : 1/slk ≤ 1/(10^6*thin) := by
      apply one_div_le_one_div_of_le (mul_pos (by norm_num) thin_pos)
      linarith only [thin_slk]
    have y : 1/(10^6*thin) = 1/thin/10^6 := by rw [div_div,mul_comm]
    have z : 1 ≤ 1/slk := by rw [le_div_iff₀ p]; linarith only [slk_lt]
    have e : spread = 192+20000*(1/slk) := by unfold spread; ring
    rw [y] at x
    rw [e]
    linarith only [x,z,f]
  have sp : 0 ≤ spread := by linarith only [spread_ge]
  refine (mul_le_mul_of_nonneg_left l sp).trans ?_
  rw [← b,pow_succ (cube M) 2]
  linarith only [mul_le_mul_of_nonneg_left k (sq_nonneg (cube M))]

theorem separation (h : threshold ≤ u) (S : Sampling (index u) n M)
    (g : Recipe M t) : 192*((t.length:ℝ)+2) ≤ T M :=
  (mul_le_mul_of_nonneg_right spread_ge (by positivity)).trans (separation_wide h S g)

end Saddle

namespace Saddle
variable {u n M R b l L : ℕ} {t : List ℕ}

theorem radii (m : 1 ≤ rt M) (p : 1 ≤ l) (le : l ≤ L) :
    (rt M)^(-(2:ℝ)/3) ≤ delta M L l ∧ delta M L l ≤ 1 := by
  rw [delta,if_neg (by omega : l ≠ 0)]
  constructor
  · exact rpow_le_rpow_of_exponent_le m (le_add_of_nonneg_right (by positivity))
  · apply rpow_le_one_of_one_le_of_nonpos m
    have a : (l:ℝ) ≤ L := by exact_mod_cast le
    have b : (l:ℝ)/(3*(L+1)) ≤ 1/3 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith

theorem radius_pos (m : 0 < M) (p : 1 ≤ l) : 0 < delta M L l := by
  have r := rt_pos m
  rw [delta,if_neg (by omega : l ≠ 0)]
  positivity

theorem stretch_by (K : ℝ) (m : 0 < M) (p : 1 ≤ l) (room : 3*K*((L:ℝ)+1) ≤ T M) :
    K*delta M L l ≤ delta M L (l+1) := by
  have pm : 0 < rt M := rt_pos m
  have a : K ≤ (rt M)^(1/(3*((L:ℝ)+1))) := by
    rw [Real.rpow_def_of_pos pm,← mul_div_assoc,mul_one]
    apply le_trans _ (add_one_le_exp _)
    have q : K ≤ T M/(3*((L:ℝ)+1)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [room]
    unfold T at q
    linarith
  simp only [delta,if_neg (by omega : l ≠ 0),Nat.succ_ne_zero,if_false,Nat.cast_add,Nat.cast_one]
  rw [add_div,← add_assoc,Real.rpow_add pm _ (1/(3*((L:ℝ)+1))),mul_comm K]
  exact mul_le_mul_of_nonneg_left a (by positivity)

theorem stretch (m : 0 < M) (p : 1 ≤ l) (room : 192*((L:ℝ)+1) ≤ T M) :
    64*delta M L l ≤ delta M L (l+1) :=
  stretch_by 64 m p (by linarith only [room])

theorem first_margin (h : threshold ≤ u) (S : Sampling (index u) n M) (p : 1 ≤ L) :
    100*(col:ℝ) ≤ delta M L 1 * startBlock M * √(rt M) := by
  have big := big_M S
  have m : (1:ℝ) ≤ rt M := by exact_mod_cast rt_le (show 1 ≤ M by omega)
  have mp : 0 < rt M := by linarith
  have pt : 0 < T M := by linarith [large h S]
  obtain ⟨_,a,b⟩ := first_room h S
  have v : (rt M)^((1:ℝ)/3) ≤ delta M L 1 * rt M := by
    have j := mul_le_mul_of_nonneg_right (radii m le_rfl p).1 mp.le
    rw [← Real.rpow_add_one mp.ne',show -(2:ℝ)/3 + 1 = 1/3 by norm_num] at j
    exact j
  have e := mul_le_mul_of_nonneg_right b (Real.sqrt_nonneg (rt M))
  rw [← sq,sq_sqrt mp.le] at e
  have w := mul_le_mul_of_nonneg_left e (radius_pos (L:=L) (by omega : 0 < M) le_rfl).le
  apply le_of_mul_le_mul_right _ (by positivity : 0 < T M ^ 5)
  have c := mul_le_mul_of_nonneg_right (col_T S) (pow_pos pt 5).le
  have s := scale_power (large h S) mp
  linarith only [v,w,c,s,mul_nonneg (Nat.cast_nonneg (α:=ℝ) col) (pow_pos pt 5).le]

end Saddle

namespace Saddle
variable {M R b l L : ℕ}

theorem coefficient {p : ℝ} (pos : 0 < p) (small : p ≤ 1/100) :
    17/25 ≤ log (1+p)/(alpha*p) ∧ log (1+p)/(alpha*p) ≤ 1 := by
  obtain ⟨a,b⟩ := alpha_bounds
  have y : 0 < alpha*p := mul_pos (by linarith) pos
  rw [le_div_iff₀ y,div_le_iff₀ y]
  constructor
  · apply le_trans _ (log_ratio pos.le)
    rw [le_div_iff₀ (by positivity)]
    have m := mul_le_mul b (add_le_add_right small 1) (by positivity) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_right m pos.le,pos]
  · linarith only [log_le_sub_one_of_pos (by positivity : 0 < 1+p),
      mul_le_mul_of_nonneg_right a pos.le]

theorem coefficient_low {p : ℝ} (pos : 0 < p) :
    (1-p)/alpha ≤ log (1+p)/(alpha*p) := by
  have a := alpha_pos
  rw [div_le_div_iff₀ a (mul_pos a pos)]
  have b := log_ratio pos.le
  rw [div_le_iff₀ (by positivity)] at b
  have c : (1-p)*p ≤ log (1+p) := by
    have d := log_nonneg (show (1:ℝ) ≤ 1+p by linarith)
    by_cases e : p ≤ 1
    · nlinarith only [mul_le_mul_of_nonneg_left b (sub_nonneg.mpr e),d,sq_nonneg p,
        mul_nonneg (sq_nonneg p) d]
    · nlinarith only [d,e,pos]
  nlinarith only [mul_le_mul_of_nonneg_right c a.le]

structure ValidStep (M R b : ℕ) : Prop where
  wide : 400 ≤ R
  before : (R:ℝ) < goal M
  positive : 0 < b
  small : 100*b ≤ R
  tiny : (b:ℝ) ≤ 2*thin*R
  tall : 16 ≤ slk*R

theorem ValidStep.mass (h : ValidStep M R b) : 0 < M := by
  have a := h.before
  have w := h.wide
  by_contra! z
  have z' : M = 0 := by omega
  have r : rt M ≤ 1 := by simpa [z'] using rt_high M
  have s := goal_sq M
  have c : gam/alpha ≤ 1 := by
    rw [div_le_one alpha_pos]; linarith only [gam_lt,alpha_low]
  have g : goal M ^2 ≤ 1 := by
    rw [s]
    exact (mul_le_mul c r (rt_nonneg M) zero_le_one).trans_eq (one_mul 1)
  have w' : (400:ℝ) ≤ R := by exact_mod_cast w
  nlinarith only [g,a,w']

theorem ValidStep.below (h : ValidStep M R b) : (R:ℝ)^2 < gam/alpha*rt M := by
  rw [← goal_sq]
  exact pow_lt_pow_left₀ h.before (Nat.cast_nonneg _) (by decide)

theorem ValidStep.square (h : ValidStep M R b) : (R:ℝ)^2 ≤ rt M := by
  refine h.below.le.trans (mul_le_of_le_one_left (rt_nonneg M) ?_)
  rw [div_le_one alpha_pos]
  linarith only [gam_lt,alpha_low]

theorem ValidStep.nat (h : ValidStep M R b) : R^2 ≤ M := by
  have a : (8:ℝ) ≤ R^2 := by
    have w : (400:ℝ) ≤ R := by exact_mod_cast h.wide
    nlinarith only [w]
  have b := h.square
  have c : 8 ≤ M+1 := by exact_mod_cast a.trans (b.trans (rt_high M))
  have d : (R:ℝ)^2 ≤ 25/32*rt M := by
    refine h.below.le.trans (mul_le_mul_of_nonneg_right ?_ (rt_nonneg M))
    rw [div_le_iff₀ alpha_pos]
    linarith only [gam_lt,alpha_low]
  have e : (400:ℝ)^2 ≤ R^2 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast h.wide) 2
  have f : (R:ℝ)^2 < M+1 := by linarith only [d,e,b,rt_high M]
  have g : R^2 < M+1 := by exact_mod_cast f
  omega

theorem saddle_identity (h : ValidStep M R b) (p : 1 ≤ l) (L : ℕ) :
    rawHeight M L l R b * (delta M L l * R) + (R:ℝ)^2 =
      (rt M)*(log (1+(b:ℝ)/R)/(alpha*((b:ℝ)/R))) := by
  have m : 0 < M := h.mass
  have r : 0 < R := by have := h.wide;omega
  have s := h.positive
  have a : 0 < alpha := alpha_pos
  have v := radius_pos (L:=L) m p
  have y := Real.sq_sqrt (rt_nonneg M)
  have q := Real.sqrt_pos.2 (rt_pos m)
  have rr : (0:ℝ) < R := by exact_mod_cast r
  have t := rt_pos m
  unfold rawHeight centre
  have y3 : √(rt M)^3 = √(rt M)*rt M := by rw [pow_succ,y,mul_comm]
  field_simp
  ring_nf
  rw [y3]
  ring

theorem raw_bounds (h : ValidStep M R b) (p : 1 ≤ l) (L : ℕ) :
    slk*rt M ≤ 2*(rawHeight M L l R b * (delta M L l * R)) ∧
    rawHeight M L l R b * (delta M L l * R) ≤ rt M := by
  have r : 0 < R := by have := h.wide;omega
  have rr : (0:ℝ) < R := by exact_mod_cast r
  have s := h.positive
  have v : (b:ℝ)/R ≤ 1/100 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]
    exact_mod_cast h.small
  have v' : (b:ℝ)/R ≤ 2*thin := (div_le_iff₀ rr).mpr h.tiny
  have pp : 0 < (b:ℝ)/R := by positivity
  obtain ⟨_,c⟩ := coefficient pp v
  have a := coefficient_low pp
  have g := saddle_identity h p L
  have w := h.below
  have n := rt_nonneg M
  constructor
  · have k : slk/2+gam/alpha ≤ (1-(b:ℝ)/R)/alpha := by
      rw [le_div_iff₀ alpha_pos,add_mul,div_mul_cancel₀ _ alpha_pos.ne']
      have t := thin_slk
      have u := mul_le_mul_of_nonneg_left alpha_bounds.2 slk_pos.le
      have e : gam = 1-slk := by unfold slk; ring
      linarith only [v',t,u,e,slk_pos]
    have z := mul_le_mul_of_nonneg_left (k.trans a) n
    linarith only [g,w,z]
  · linarith only [g,sq_nonneg (R:ℝ),mul_le_mul_of_nonneg_left c n]

end Saddle

namespace Saddle
variable {M R b l L : ℕ}

theorem raw_large (h : ValidStep M R b) (p : 1 ≤ l) (le : l ≤ L) :
    8 ≤ rawHeight M L l R b := by
  have m : 0 < M := h.mass
  have mr : (1:ℝ) ≤ rt M := by exact_mod_cast rt_le m
  have rr : (0:ℝ) < R := by exact_mod_cast (show 0 < R by have := h.wide; omega)
  have u := mul_le_mul_of_nonneg_right (radii mr p le).2 rr.le
  have a := (raw_bounds h p L).1
  have d := radius_pos (L:=L) m p
  have q := mul_le_mul_of_nonneg_left h.square slk_pos.le
  have t := mul_le_mul_of_nonneg_right h.tall rr.le
  apply le_of_mul_le_mul_right _ (mul_pos d rr)
  linarith only [u,a,q,t]

theorem rounded (h : ValidStep M R b) (p : 1 ≤ l) (le : l ≤ L) :
    1 < height M L l R b ∧
    |(height M L l R b:ℝ) - rawHeight M L l R b| ≤ 1/2 := by
  have a := raw_large h p le
  let y := rawHeight M L l R b
  have b1 : 8 ≤ y := a
  have w := Nat.lt_floor_add_one (y+1/2)
  have z := Nat.floor_le (by linarith : 0 ≤ y+1/2)
  change 1 < ⌊y+1/2⌋₊ ∧ |(⌊y+1/2⌋₊:ℝ) - y| ≤ 1/2
  refine ⟨?_,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  exact_mod_cast (show (1:ℝ) < ⌊y+1/2⌋₊ by linarith)

theorem height_drop {c : ℕ} (h : ValidStep M R b) (g : ValidStep M (R+b) c)
    (p : 1 ≤ l) (le : l+1 ≤ L) (room : spread*((L:ℝ)+1) ≤ T M) :
    height M L (l+1) (R+b) c < height M L l R b := by
  have m : 0 < M := h.mass
  have q : 0 < R := by have := h.wide;omega
  have qr : (0:ℝ) < R := by exact_mod_cast q
  have y := radius_pos (L:=L) m p
  have sp := slk_pos
  have st := stretch_by (L:=L) (4/slk) m p (by
    refine (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans room
    unfold spread
    linarith only [show 3*(4/slk) = 12*(1/slk) by ring,show 20000/slk = 20000*(1/slk) by ring,
      show 0 < 1/slk by positivity])
  have v := mul_le_mul st (show (R:ℝ) ≤ (↑(R+b):ℝ) by
    exact_mod_cast Nat.le_add_right _ _) (by positivity) (radius_pos m (by omega)).le
  have a := raw_large g (by omega : 1 ≤ l+1) le
  have w := mul_le_mul_of_nonneg_left v (show 0 ≤ rawHeight M L (l+1) (R+b) c by linarith)
  have e : slk*(4/slk*delta M L l*R) = 4*(delta M L l*R) := by field_simp; ring
  have w' := mul_le_mul_of_nonneg_left (w.trans (raw_bounds g (by omega : 1 ≤ l+1) L).2) sp.le
  have u : 2*rawHeight M L (l+1) (R+b) c ≤ rawHeight M L l R b := by
    apply le_of_mul_le_mul_right _ (mul_pos y qr)
    rw [mul_left_comm,e] at w'
    linarith only [w',(raw_bounds h p L).1]
  have j := (abs_le.mp (rounded g (by omega) le).2).2
  have k := (abs_le.mp (rounded h p (by omega : l ≤ L)).2).1
  exact_mod_cast (show (height M L (l+1) (R+b) c:ℝ) < height M L l R b by
    linarith only [j,k,u,a])

end Saddle

namespace Saddle
variable {u n M R b l L : ℕ} {t : List ℕ}

theorem following (p : 0 < step M) (s : step M ≤ thin)
    (big : 400 ≤ R) (w : 2 ≤ step M*R) (pre : (R:ℝ) < goal M) :
    ValidStep M R ⌈step M*R⌉₊ := by
  have v : 0 < R := by omega
  have a : 0 < step M * R := by positivity
  have b : (400:ℝ) ≤ R := by exact_mod_cast big
  have c := Nat.ceil_lt_add_one a.le
  have d := mul_le_mul_of_nonneg_right s (Nat.cast_nonneg (α:=ℝ) R)
  have e := mul_le_mul_of_nonneg_right thin_le (Nat.cast_nonneg (α:=ℝ) R)
  have f := mul_le_mul_of_nonneg_right thin_slk (Nat.cast_nonneg (α:=ℝ) R)
  refine ⟨big,pre,Nat.ceil_pos.mpr a,?_,by linarith only [c,d,w],by linarith only [w,d,f]⟩
  exact_mod_cast (show 100*(⌈step M*R⌉₊:ℝ) ≤ R by linarith only [b,c,d,e])

theorem initial_step (h : threshold ≤ u) (S : Sampling (index u) n M) :
    ValidStep M (startBlock M) (second M) := by
  obtain ⟨a,s⟩ := step_fine (initial h) S
  obtain ⟨_,_,low,wide,big⟩ := first_bounds (initial h) S
  have eq : ((2:ℝ)^firstIndex M) = (startBlock M:ℝ) := by unfold startBlock; push_cast; rfl
  rw [eq] at low wide big
  obtain ⟨d,e,_⟩ := odd_bounds (show 0 < step M * (startBlock M:ℝ) by linarith only [wide])
  have z : second M % 2 = 1 := d
  have v : (second M:ℝ)-1 < step M * (startBlock M:ℝ) := e
  have q : (0:ℝ) ≤ startBlock M := Nat.cast_nonneg _
  have d := mul_le_mul_of_nonneg_right s q
  have e := mul_le_mul_of_nonneg_right thin_le q
  have f := mul_le_mul_of_nonneg_right thin_slk q
  refine ⟨by exact_mod_cast big,low,by omega,?_,by linarith only [v,d,wide],
    by linarith only [wide,d,f]⟩
  exact_mod_cast (show 100*(second M:ℝ) ≤ startBlock M by linarith only [big,v,d,e])

theorem height_cap (h : threshold ≤ u) (S : Sampling (index u) n M) (p : 1 ≤ L) :
    col*(2*(height M L 1 (startBlock M) (second M) + startBlock M)) ≤ M*M.sqrt := by
  let H := rawHeight M L 1 (startBlock M) (second M)
  have st := initial_step h S
  have g : 8 ≤ H := raw_large st le_rfl p
  have v := mul_le_mul_of_nonneg_left (first_margin h S p) (by linarith : 0 ≤ H)
  have q := mul_le_mul_of_nonneg_right (raw_bounds st le_rfl L).2 (Real.sqrt_nonneg (rt M))
  have cp := col_one
  have w : 100*(col*H) ≤ rt M*√(rt M) := by unfold H at *;linarith only [v,q]
  have cs : (col:ℝ) ≤ M.sqrt := by
    have c1 : col ≤ M.sqrt := by
      rw [Nat.le_sqrt]
      refine (Nat.mul_le_mul S.col_le S.col_le).trans ?_
      rw [← pow_add]
      exact (Nat.pow_le_pow_right (by decide) (by have := S.big; omega)).trans (size_bracket S).1
    exact_mod_cast c1
  have big := big_M S
  have sm : 8 ≤ M.sqrt := Nat.le_sqrt.mpr (by omega)
  have sl : √(rt M) ≤ (M.sqrt:ℝ)+1 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,(rt_high M).trans ?_⟩
    have a := Nat.lt_succ_sqrt M
    rw [sq]
    exact_mod_cast a
  have rr : startBlock M ≤ M :=
    (Nat.le_self_pow (by decide : 2≠0) (startBlock M)).trans st.nat
  have c := (abs_le.mp (rounded st le_rfl p).2).2
  have x : (8:ℝ) ≤ M.sqrt := by exact_mod_cast sm
  have y : (startBlock M:ℝ) ≤ M := by exact_mod_cast rr
  have y1 : (startBlock M:ℝ) ≤ M.sqrt := by
    exact_mod_cast Nat.le_sqrt.mpr ((sq (startBlock M)).symm.le.trans st.nat)
  have y2 : (col:ℝ)*startBlock M ≤ M :=
    (mul_le_mul cs y1 (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans
      (by exact_mod_cast Nat.sqrt_le M)
  have m : (100:ℝ) ≤ M := by exact_mod_cast (show 100 ≤ M by omega)
  have k := mul_le_mul (rt_high M) sl (Real.sqrt_nonneg _) (by positivity)
  have c' := mul_le_mul_of_nonneg_left c (by linarith only [cp] : (0:ℝ) ≤ col)
  have a : col*(2*((height M L 1 (startBlock M) (second M):ℝ)+startBlock M)) ≤ M*(M.sqrt:ℝ) := by
    unfold H at w
    unfold H at c'
    have c2 : (col:ℝ) ≤ M := cs.trans (by exact_mod_cast Nat.sqrt_le_self M)
    linarith only [w,c',y2,c2,k,m,x,mul_le_mul_of_nonneg_left x (Nat.cast_nonneg (α:=ℝ) M),
      mul_le_mul_of_nonneg_right m (Nat.cast_nonneg (α:=ℝ) M.sqrt)]
  exact_mod_cast a

end Saddle

namespace Saddle
open Layout
variable {u n M R b l L : ℕ} {t : List ℕ}

def heights (M L : ℕ) : ℕ → ℕ → List ℕ → List (ℕ × ℕ)
  | _, _, [] => []
  | l, R, b::xs => (b, height M L l R b) :: heights M L (l+1) (R+b) xs

theorem counts_heights (M L : ℕ) (t : List ℕ) (l R : ℕ) :
    counts (heights M L l R t) = t := by
  induction t generalizing l R with
  | nil => rfl
  | cons b xs ih =>
    simp only [heights,counts,List.map_cons,Prod.fst]
    exact congrArg (List.cons b) (ih (l+1) (R+b))

theorem ladder (p : 0 < step M) (s : step M ≤ thin) (room : spread*((L:ℝ)+1) ≤ T M)
    (wide : 2 ≤ step M*R)
    (st : ValidStep M R b) (lo : 1 ≤ l) (top : l+t.length ≤ L)
    (g : Tail M (R+b) t) :
    (expand (heights M L (l+1) (R+b) t)).Pairwise (· ≥ ·) ∧
    ∀ i ∈ expand (heights M L (l+1) (R+b) t), 1 < i ∧ i < height M L l R b := by
  induction t generalizing R b l with
  | nil => simp [heights,expand]
  | cons c t ih =>
    cases g with
    | more _ _ before next =>
      rw [List.length_cons] at top
      have wide' : 2 ≤ step M*(↑(R+b):ℝ) := wide.trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_add_right R b) p.le)
      have new := following p s (by have := st.wide;omega : 400 ≤ R+b) wide' before
      obtain ⟨a,d⟩ := ih wide' new (by omega : 1 ≤ l+1) (by omega) next
      have z := height_drop st new lo (by omega : l+1 ≤ L) room
      have e := (rounded new (by omega : 1 ≤ l+1) (by omega : l+1 ≤ L)).1
      rw [heights,expand]
      refine ⟨List.pairwise_append.mpr ⟨List.pairwise_replicate.mpr (.inr le_rfl),a,?_⟩,?_⟩
      · intro i hi j hj
        rw [(List.mem_replicate.mp hi).2]
        exact (d j hj).2.le
      · intro i hi
        rcases List.mem_append.mp hi with w|w
        · rw [(List.mem_replicate.mp w).2];exact ⟨e,z⟩
        · exact ⟨(d i w).1,(d i w).2.trans z⟩

theorem room (h : threshold ≤ u) (S : Sampling (index u) n M) (g : Recipe M t) :
    192*((↑(t.length+1):ℝ)+1) ≤ T M := by
  push_cast
  linarith only [separation h S g]

theorem room_wide (h : threshold ≤ u) (S : Sampling (index u) n M) (g : Recipe M t) :
    spread*((↑(t.length+1):ℝ)+1) ≤ T M := by
  push_cast
  refine (le_of_eq ?_).trans (separation_wide h S g)
  ring

theorem start_wide (h : threshold ≤ u) (S : Sampling (index u) n M) :
    2 ≤ step M*(startBlock M:ℝ) := by
  have a := (first_bounds (initial h) S).2.2.2.1
  unfold startBlock
  push_cast
  exact a

def analyticHeights (h : threshold ≤ u) (S : Sampling (index u) n M)
    (g : Recipe M t) : Heights M t :=
  let v := step_fine (initial h) S
  let q := ladder v.1 v.2 (room_wide h S g) (start_wide h S) (initial_step h S)
    (l:=1) le_rfl (show 1+t.length ≤ t.length+1 by omega) g.follows
  { H := height M (t.length+1) 1 (startBlock M) (second M)
    rest := heights M (t.length+1) 2 (startBlock M+second M) t
    shape := counts_heights _ _ _ _ _
    sorted := q.1
    next := (rounded (initial_step h S) le_rfl (by omega : 1 ≤ t.length+1)).1
    later := q.2
    high := height_cap h S (by omega) }

end Saddle

end Contour.Tilt
