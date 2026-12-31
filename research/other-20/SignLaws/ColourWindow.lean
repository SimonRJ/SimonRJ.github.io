import SignLaws.ColourMass
import SignLaws.Coloured

/-!
# The chance of an exact total size

For `c` colours with a common scale, the total size of the random partitions equals a given
number near its mean with at least the probability that a single partition gives, up to a
constant. The power of the size in this bound does not depend on the number of colours.
-/
noncomputable section
open Real Finset Filter Topology
namespace SignLaws.Colours
open OPAC038 OPAC038.Tilt OPAC038.Tilt.ExactDegree OPAC038.Singletons SignLaws.Growth

variable {N L n m : ℕ} {v h : ℝ}

/-- The Boltzmann weights at any rate have at most the full mass. -/
theorem boltz (hv : 0 < v) (N : ℕ) :
    prodZ v N * ∑ x : Box N, exp (-(v*deg x)) ≤ 1 := by
  have e (x : Box N) : exp (-(v*deg x)) = ∏ i : Fin N, exp (-(v*((i.val:ℝ)+1)))^(x i).val := by
    rw [deg_sum]
    simp_rw [← exp_nat_mul]
    rw [← exp_sum]
    congr 1
    push_cast
    rw [mul_sum,← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold Tilt.part; push_cast; ring
  simp_rw [e]
  rw [← Fintype.prod_sum (κ := fun _ : Fin N => Fin (N+1))
    (fun i j => exp (-(v*((i.val:ℝ)+1)))^j.val),prodZ,← prod_mul_distrib]
  refine prod_le_one (fun i _ => mul_nonneg (factor_pos hv i.val).le
    (sum_nonneg fun _ _ => by positivity)) fun i _ => ?_
  rw [Fin.sum_univ_eq_sum_range (fun j => exp (-(v*((i.val:ℝ)+1)))^j),mul_neg_geom_sum]
  linarith [pow_pos (exp_pos (-(v*((i.val:ℝ)+1)))) (N+1)]

theorem law_eq (L : ℕ) (x : Box N) : law L x = prodZ (1/L) N * exp (-(1/L*deg x)) := by
  rw [law_formula,Z_eq]; congr 3; ring

/-- The exponential moment of the size. -/
theorem moment (hL : 0 < L) (hv : 0 < v) (N : ℕ) :
    ∑ x : Box N, law L x * exp ((1/L-v)*deg x) ≤ exp ((1/L-v)*mean v N) := by
  have p := prodZ_pos hv N
  have b := boltz hv N
  have s : ∑ x : Box N, law L x * exp ((1/L-v)*deg x) =
      prodZ (1/L) N * ∑ x : Box N, exp (-(v*deg x)) := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [law_eq,mul_assoc,← exp_add]
    congr 2; ring
  rw [s]
  refine (mul_le_mul_of_nonneg_right (ratio_le hv (by positivity) N)
    (sum_nonneg fun _ _ => (exp_pos _).le)).trans ?_
  calc _ = (prodZ v N * ∑ x : Box N, exp (-(v*deg x)))*exp ((1/L-v)*mean v N) := by ring
    _ ≤ 1*_ := mul_le_mul_of_nonneg_right b (exp_pos _).le
    _ = _ := one_mul _

/-- A tail of the size from an exponential moment. -/
theorem tail (hL : 0 < L) (hv : 0 < v) (N : ℕ) (b C : ℝ) (P : Box N → Prop) [DecidablePred P]
    (hP : ∀ x, P x → b ≤ (1/L-v)*deg x) (hC : (1/L-v)*mean v N - b ≤ C) :
    ∑ x ∈ univ.filter P, law L x ≤ exp C := by
  have a : ∑ x ∈ univ.filter P, law L x ≤ exp (-b) * ∑ x : Box N, law L x * exp ((1/L-v)*deg x) := by
    rw [mul_sum]
    refine le_trans (sum_le_sum fun x hx => ?_) (sum_le_univ_sum_of_nonneg fun x =>
      mul_nonneg (exp_pos _).le (mul_nonneg (law_nonneg hL x) (exp_pos _).le))
    have := hP x (mem_filter.mp hx).2
    rw [mul_left_comm,← exp_add]
    exact le_mul_of_one_le_right (law_nonneg hL x) (one_le_exp (by linarith))
  refine a.trans ((mul_le_mul_of_nonneg_left (moment hL hv N) (exp_pos _).le).trans ?_)
  rw [← exp_add,exp_le_exp]
  linarith

theorem exp_small : exp (-3) ≤ 1/8 := by
  have a : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
  have b := pow_le_pow_left₀ (by norm_num) a 3
  rw [← exp_nat_mul] at b
  rw [Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by norm_num at b ⊢; exact b)

theorem far_small {L N : ℕ} (hL : 64 ≤ L) (hN : 4*L^2 ≤ N) :
    ((N:ℝ)+1)*exp (-((N:ℝ)/L)) ≤ 1/L := by
  have l : (64:ℝ) ≤ L := by exact_mod_cast hL
  have k : 4*(L:ℝ)^2 ≤ N := by exact_mod_cast hN
  have lp : (0:ℝ) < L := by linarith
  set y := (N:ℝ)/L with hy
  have y4 : 4*(L:ℝ) ≤ y := by rw [hy,le_div_iff₀ lp]; nlinarith
  have ny : (N:ℝ) = L*y := by rw [hy]; field_simp
  have e : y^4/256 ≤ exp y := by
    have a : y/4 ≤ exp (y/4) := by linarith [add_one_le_exp (y/4)]
    have b := pow_le_pow_left₀ (by linarith) a 4
    rw [← exp_nat_mul] at b
    calc y^4/256 = (y/4)^4 := by ring
      _ ≤ _ := b
      _ = exp y := by congr 1; push_cast; ring
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) lp,ny,one_mul]
  refine le_trans ?_ e
  have yp : 0 < y := by linarith
  have a1 : (4*(L:ℝ))^3 ≤ y^3 := pow_le_pow_left₀ (by linarith) y4 3
  have a2 := mul_le_mul_of_nonneg_right a1 yp.le
  have a3 : 16*(L:ℝ)^2 ≤ (L:ℝ)^3/4 := by nlinarith only [mul_le_mul_of_nonneg_right l (sq_nonneg (L:ℝ))]
  have a4 := mul_le_mul_of_nonneg_right a3 yp.le
  have a5 : (L:ℝ) ≤ (L:ℝ)^2*y := by
    have : 1 ≤ (L:ℝ)*y := by nlinarith only [l,y4]
    nlinarith only [mul_le_mul_of_nonneg_left this lp.le]
  nlinarith only [a2,a4,a5]

theorem step_facts {L : ℕ} (hL : 64 ≤ L) :
    8 ≤ √(L:ℝ) ∧ √(L:ℝ)^2 = L ∧ 0 < 1/√(L:ℝ) ∧ 1/√(L:ℝ) ≤ 1/8 ∧
    1/((L:ℝ)*√(L:ℝ))*(L*√(L:ℝ)) = 1 ∧ 1/((L:ℝ)*√(L:ℝ)) = 1/L*(1/√(L:ℝ)) ∧
    1/((L:ℝ)*√(L:ℝ))*(L:ℝ)^2*(1/√(L:ℝ)) = 1 ∧ 1 ≤ Limit.alpha^2 ∧ Limit.alpha^2 ≤ 21/10 := by
  have l : (64:ℝ) ≤ L := by exact_mod_cast hL
  have lp : (0:ℝ) < L := by linarith
  have rs : √(L:ℝ)^2 = L := Real.sq_sqrt lp.le
  have r8 : 8 ≤ √(L:ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have rp : 0 < √(L:ℝ) := by linarith
  have a1 := Saddle.alpha_bounds.1
  have a2 := Saddle.alpha_bounds.2
  change 1 ≤ Limit.alpha at a1
  change Limit.alpha ≤ 36/25 at a2
  refine ⟨r8,rs,by positivity,one_div_le_one_div_of_le (by norm_num) r8,
    one_div_mul_cancel (by positivity),(one_div_mul_one_div _ _).symm,?_,by nlinarith,by nlinarith⟩
  have : 1/((L:ℝ)*√(L:ℝ))*(L:ℝ)^2*(1/√(L:ℝ)) = L/√(L:ℝ)^2 := by
    have e : (L:ℝ)^2 = L*√(L:ℝ)^2 := by rw [rs,sq]
    field_simp
    first | done | linear_combination (L:ℝ)*e | linear_combination e | nlinarith only [e]
  rw [this,rs,div_self lp.ne']

theorem upper_number {A l r h x m : ℝ} (hA : A ≤ 21/10) (A0 : 1 ≤ A) (hx : h*(l*r) = 1)
    (h1 : h*l^2*x = 1) (hp : 0 < h) (hm : m ≤ A*l^2*(1+4*x)) :
    h*m-h*(A*l^2+20*(l*r)) ≤ -3 := by
  have g := mul_le_mul_of_nonneg_left hm hp.le
  have k : h*(A*l^2*(1+4*x)) = h*(A*l^2)+4*A := by linear_combination (4*A)*h1
  linarith only [g,k,hx,hA]

theorem lower_number {A l r h x m : ℝ} (hA : A ≤ 21/10) (A0 : 1 ≤ A) (hx : h*(l*r) = 1)
    (h1 : h*l^2*x = 1) (hp : 0 < h) (l1 : 64 ≤ l) (r8 : 8 ≤ r) (x0 : 0 ≤ x)
    (hm : (1-1/l)*(A*l^2*(1-2*x)-2*l-1) ≤ m) :
    -h*m-(-h*(A*l^2-20*(l*r))) ≤ -3 := by
  have lp : 0 < l := by linarith
  have g := mul_le_mul_of_nonneg_left hm hp.le
  have k1 : A*l^2*(1-2*x)-2*l-1-A*l ≤ (1-1/l)*(A*l^2*(1-2*x)-2*l-1) := by
    have a : (1-1/l)*(A*l^2*(1-2*x)-2*l-1) = A*l^2*(1-2*x)-2*l-1-A*l+(2*A*l*x+2+1/l) := by
      field_simp; ring
    have b : 0 ≤ 2*A*l*x+2+1/l := by positivity
    linarith only [a,b]
  have k2 : h*(A*l^2*(1-2*x)) = h*(A*l^2)-2*A := by linear_combination (-2*A)*h1
  have k3 : h*(2*l+1+A*l) ≤ 1 := by
    have a : 2*l+1+A*l ≤ l*r := by
      nlinarith only [mul_le_mul_of_nonneg_left r8 lp.le,mul_le_mul_of_nonneg_right hA lp.le,l1]
    exact (mul_le_mul_of_nonneg_left a hp.le).trans_eq hx
  have k4 := mul_le_mul_of_nonneg_left k1 hp.le
  linarith only [g,k2,k3,k4,hx,hA]

theorem above (hL : 64 ≤ L) (N : ℕ) : ∑ x ∈ univ.filter (fun x : Box N =>
    Limit.alpha^2*(L:ℝ)^2+20*(L*√(L:ℝ)) ≤ deg x), law L x ≤ 1/8 := by
  obtain ⟨r8,-,x0,x1,hx,hh,h1,A0,A⟩ := step_facts hL
  have L0 : 0 < L := by omega
  have lp : (0:ℝ) < L := by exact_mod_cast L0
  set x := 1/√(L:ℝ)
  set h := 1/((L:ℝ)*√(L:ℝ))
  have li : 0 < 1/(L:ℝ) := by positivity
  have hp : 0 < h := by rw [hh]; positivity
  have ve : 1/(L:ℝ)-h = 1/L*(1-x) := by rw [hh]; ring
  have vp : 0 < 1/(L:ℝ)-h := by rw [ve]; exact mul_pos li (by linarith only [x1])
  refine (tail L0 vp N (h*(Limit.alpha^2*(L:ℝ)^2+20*(L*√(L:ℝ)))) (-3) _
    (fun x hx => ?_) ?_).trans exp_small
  · rw [sub_sub_cancel]; exact mul_le_mul_of_nonneg_left hx hp.le
  · rw [sub_sub_cancel]
    refine upper_number A A0 hx h1 hp ((mean_upper vp N).trans ?_)
    have y0 : 0 < 1-x := by linarith only [x1]
    have e : Limit.alpha^2/(1/L-h)^2 = Limit.alpha^2*(L:ℝ)^2*(1/(1-x)^2) := by
      rw [ve]; field_simp
    have f : 1/(1-x)^2 ≤ 1+4*x := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [x0,x1,mul_pos x0 x0,mul_pos (mul_pos x0 x0) x0,mul_nonneg x0.le (sub_nonneg.mpr x1)]
    rw [e]; exact mul_le_mul_of_nonneg_left f (by positivity)

theorem below (hL : 64 ≤ L) (hN : 4*L^2 ≤ N) : ∑ x ∈ univ.filter (fun x : Box N =>
    (deg x:ℝ) ≤ Limit.alpha^2*(L:ℝ)^2-20*(L*√(L:ℝ))), law L x ≤ 1/8 := by
  obtain ⟨r8,-,x0,x1,hx,hh,h1,A0,A⟩ := step_facts hL
  have L0 : 0 < L := by omega
  have l : (64:ℝ) ≤ L := by exact_mod_cast hL
  have lp : (0:ℝ) < L := by exact_mod_cast L0
  set x := 1/√(L:ℝ)
  set h := 1/((L:ℝ)*√(L:ℝ))
  have li : 0 < 1/(L:ℝ) := by positivity
  have l1 : 1/(L:ℝ) ≤ 1 := by rw [div_le_one lp]; linarith only [l]
  have hp : 0 < h := by rw [hh]; positivity
  have ve : 1/(L:ℝ)+h = 1/L*(1+x) := by rw [hh]; ring
  have vp : 0 < 1/(L:ℝ)+h := by positivity
  have y0 : 0 < 1+x := by linarith only [x0]
  refine (tail L0 vp N (-h*(Limit.alpha^2*(L:ℝ)^2-20*(L*√(L:ℝ)))) (-3) _
    (fun x hx => ?_) ?_).trans exp_small
  · rw [show 1/(L:ℝ)-(1/L+h) = -h by ring]
    exact mul_le_mul_of_nonpos_left hx (by linarith only [hp])
  · rw [show 1/(L:ℝ)-(1/L+h) = -h by ring]
    refine lower_number A A0 hx h1 hp l r8 x0.le ?_
    have z : ((N:ℝ)+1)*exp (-((1/(L:ℝ)+h)*N)) ≤ 1/L := by
      refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)).trans (far_small hL hN)
      rw [neg_le_neg_iff,add_mul,div_mul_eq_mul_div,one_mul]
      exact le_add_of_nonneg_right (by positivity)
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr l1)) (mean_lower vp N z l1)
    have e : Limit.alpha^2/(1/L+h)^2 = Limit.alpha^2*(L:ℝ)^2*(1/(1+x)^2) := by
      rw [ve]; field_simp
    have e2 : 2/(1/L+h) ≤ 2*L := by
      rw [ve,div_le_iff₀ (by positivity)]
      have : 2*(L:ℝ)*(1/L*(1+x)) = 2*(1+x) := by field_simp; ring
      rw [this]; linarith only [x0]
    have f : 1-2*x ≤ 1/(1+x)^2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [mul_pos x0 x0,mul_pos (mul_pos x0 x0) x0]
    rw [e]
    have q := mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ Limit.alpha^2*(L:ℝ)^2)
    linarith only [q,e2]

/-- The size lies within `20 L^(3/2)` of `α² L²` with probability at least one half. -/
theorem window (hL : 64 ≤ L) (hN : 4*L^2 ≤ N) :
    1/2 ≤ ∑ x ∈ univ.filter (fun x : Box N =>
      |(deg x:ℝ) - Limit.alpha^2*(L:ℝ)^2| ≤ 20*(L*√(L:ℝ))), law L x := by
  classical
  have l : (64:ℝ) ≤ L := by exact_mod_cast hL
  have L0 : 0 < L := by omega
  have lp : (0:ℝ) < L := by linarith
  have far := far_small hL hN
  have li : 1/(L:ℝ) ≤ 1/64 := one_div_le_one_div_of_le (by norm_num) l
  have total : 3/4 ≤ ∑ x : Box N, law L x := by
    have := Tilt.mass_lower (N:=N) (D:=(N:ℝ)/L) L0 (by rw [div_mul_cancel₀ _ lp.ne']; linarith)
    nlinarith only [this,far,li,exp_pos (-((N:ℝ)/L))]
  have up := above hL N
  have down := below hL hN
  set r := √(L:ℝ)
  have cover : ∑ x : Box N, law L x ≤
      ∑ x ∈ univ.filter (fun x : Box N =>
        |(deg x:ℝ) - Limit.alpha^2*(L:ℝ)^2| ≤ 20*(L*r)), law L x +
      (∑ x ∈ univ.filter (fun x : Box N => Limit.alpha^2*(L:ℝ)^2+20*(L*r) ≤ deg x), law L x +
      ∑ x ∈ univ.filter (fun x : Box N => (deg x:ℝ) ≤ Limit.alpha^2*(L:ℝ)^2-20*(L*r)), law L x) := by
    simp only [sum_filter]
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have q := law_nonneg L0 x
    by_cases a : |(deg x:ℝ) - Limit.alpha^2*(L:ℝ)^2| ≤ 20*(L*r)
    · rw [if_pos a]; refine le_add_of_nonneg_right (add_nonneg ?_ ?_) <;> split_ifs <;> first | exact q | exact le_rfl
    · rw [if_neg a,zero_add]
      rcases lt_abs.mp (not_le.mp a) with b | b
      · rw [if_pos (by linarith)]; refine le_add_of_nonneg_right ?_; split_ifs <;> first | exact q | exact le_rfl
      · rw [if_pos (show (deg x:ℝ) ≤ _ by linarith)]; refine le_add_of_nonneg_left ?_; split_ifs <;> first | exact q | exact le_rfl
  linarith

/-- The normalised weight of a size. -/
def wt (L N : ℕ) (m : ℕ) : ℝ := (p m:ℝ)*(Z L N*exp (-((m:ℝ)/L)))

theorem wt_nonneg (hL : 0 < L) (m : ℕ) : 0 ≤ wt L N m :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Z_nonneg hL N) (exp_pos _).le)

theorem fiber_mass (hm : m ≤ N) :
    ∑ x ∈ univ.filter (fun x : Box N => deg x = m), law L x = wt L N m := by
  have := Tilt.fiber L m hm (fun _ => true)
  simp only [List.filter_true,and_true] at this
  exact this

/-- The sizes near the mean. -/
def near (L : ℕ) : Finset ℕ := (range (4*L^2+1)).filter fun m : ℕ =>
  |(m:ℝ) - Limit.alpha^2*(L:ℝ)^2| ≤ 20*(L*√(L:ℝ))

theorem near_mass (hL : 121 ≤ L) (hN : 4*L^2 ≤ N) : 1/2 ≤ ∑ m ∈ near L, wt L N m := by
  classical
  refine (window (by omega) hN).trans (le_of_eq ?_)
  have l : (121:ℝ) ≤ L := by exact_mod_cast hL
  have a2 := Saddle.alpha_bounds.2
  change Limit.alpha ≤ 36/25 at a2
  have a0 := Limit.alpha_pos
  have s : √(L:ℝ) ≤ L/11 := by
    rw [Real.sqrt_le_iff]; exact ⟨by linarith,by nlinarith⟩
  rw [← sum_fiberwise_of_maps_to (t:=near L) (g:=fun x : Box N => deg x)]
  · refine sum_congr rfl fun m hm => ?_
    obtain ⟨h1,h2⟩ := mem_filter.mp hm
    rw [← fiber_mass (L:=L) (show m ≤ N by have := mem_range.mp h1; omega)]
    refine sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [mem_filter,mem_univ,true_and]
    constructor
    · exact fun h => h.2
    · rintro rfl; exact ⟨h2,rfl⟩
  · intro x hx
    have h := (mem_filter.mp hx).2
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_),h⟩
    have h' := (abs_le.mp h).2
    have A : Limit.alpha^2 ≤ 21/10 := by nlinarith
    have : (deg x:ℝ) ≤ 4*(L:ℝ)^2 := by
      nlinarith [mul_le_mul_of_nonneg_left s (by linarith : 0 ≤ 20*(L:ℝ)),
        mul_le_mul_of_nonneg_right A (sq_nonneg (L:ℝ))]
    exact_mod_cast this

/-- The weight of one size near the mean. -/
theorem wt_lower (K : ℝ) : ∃ κ : ℝ, 0 < κ ∧ ∀ L N m : ℕ, 0 < L →
    |(m:ℝ) - Limit.alpha^2*(L:ℝ)^2| ≤ K*(L*√(L:ℝ)) → κ/((m:ℝ)+1)^4096 ≤ wt L N m := by
  obtain ⟨c,hc,low⟩ := AllProfile.partition_lower
  refine ⟨c*exp (-K^2),by positivity,fun L N m hL h => ?_⟩
  have lp : (0:ℝ) < L := by exact_mod_cast hL
  have a1 := Saddle.alpha_bounds.1
  change 1 ≤ Limit.alpha at a1
  have rs : √(L:ℝ)^2 = L := Real.sq_sqrt lp.le
  have ms : √(m:ℝ)^2 = m := Real.sq_sqrt (Nat.cast_nonneg _)
  have r0 : 0 < √(L:ℝ) := Real.sqrt_pos.mpr lp
  have m0 := Real.sqrt_nonneg (m:ℝ)
  have d : |√(m:ℝ)-Limit.alpha*L| ≤ K*√(L:ℝ) := by
    have e : (m:ℝ) - Limit.alpha^2*(L:ℝ)^2 = (√(m:ℝ)-Limit.alpha*L)*(√(m:ℝ)+Limit.alpha*L) := by
      linear_combination -ms
    have s : (L:ℝ) ≤ √(m:ℝ)+Limit.alpha*L := by nlinarith
    rw [e,abs_mul,abs_of_pos (lt_of_lt_of_le lp s)] at h
    have := (mul_le_mul_of_nonneg_left s (abs_nonneg (√(m:ℝ)-Limit.alpha*L))).trans h
    apply le_of_mul_le_mul_right _ lp
    linarith
  have sq : (√(m:ℝ)-Limit.alpha*L)^2 ≤ K^2*L := by
    have := pow_le_pow_left₀ (abs_nonneg _) d 2
    rw [sq_abs,mul_pow,rs] at this; exact this
  have ex : -K^2 ≤ 2*Limit.alpha*√(m:ℝ) - Limit.alpha^2*L - (m:ℝ)/L := by
    have : 2*Limit.alpha*√(m:ℝ) - Limit.alpha^2*L - (m:ℝ)/L =
        -((√(m:ℝ)-Limit.alpha*L)^2/L) := by
      field_simp; linear_combination ms
    rw [this,neg_le_neg_iff,div_le_iff₀ lp]
    exact sq
  have z := Z_lower N hL
  have a := mul_le_mul (low m) (mul_le_mul_of_nonneg_right z (exp_pos (-((m:ℝ)/L))).le)
    (by positivity) (Nat.cast_nonneg _)
  refine le_trans ?_ a
  rw [div_mul_eq_mul_div,mul_assoc c,← Real.exp_add,← Real.exp_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ hc.le
  rw [Real.exp_le_exp]
  linarith only [ex]

/-- The normalised weight of a total size in `c` colours. -/
def cwt (c L N : ℕ) (m : ℕ) : ℝ := (coloured c m:ℝ)*(Z L N^c*exp (-((m:ℝ)/L)))

theorem cwt_succ (c L N m : ℕ) :
    cwt (c+1) L N m = ∑ j ∈ range (m+1), wt L N j * cwt c L N (m-j) := by
  unfold cwt wt
  rw [coloured_succ]
  push_cast
  rw [sum_mul]
  refine sum_congr rfl fun j hj => ?_
  have : j ≤ m := by have := mem_range.mp hj; omega
  rw [Nat.cast_sub this,show -((m:ℝ)/L) = -((j:ℝ)/L)+-(((m:ℝ)-j)/L) by ring,exp_add]
  ring

/-- The lower bound for the chance of an exact total size. -/
theorem cwt_lower (c : ℕ) : ∀ K : ℝ, 0 ≤ K → ∃ κ : ℝ, 0 < κ ∧ ∃ L₀ : ℕ, ∀ L N m : ℕ, L₀ ≤ L →
    4*L^2 ≤ N → |(m:ℝ) - (c+1)*(Limit.alpha^2*(L:ℝ)^2)| ≤ K*(L*√(L:ℝ)) →
      κ/((m:ℝ)+1)^4096 ≤ cwt (c+1) L N m := by
  induction c with
  | zero =>
    intro K hK
    obtain ⟨κ,k0,h⟩ := wt_lower K
    refine ⟨κ,k0,1,fun L N m hL _ hm => ?_⟩
    have := h L N m hL (by simpa using hm)
    have e : cwt (0+1) L N m = wt L N m := by
      unfold cwt wt; rw [show 0+1 = 1 from rfl,coloured_one,pow_one]
    rw [e]; exact this
  | succ c ih =>
    intro K hK
    obtain ⟨κ,k0,L₀,h⟩ := ih (K+20) (by linarith)
    obtain ⟨B,hB⟩ := exists_nat_ge ((K+20)^2)
    refine ⟨κ/2,by positivity,max L₀ (121+B),fun L N m hL hN hm => ?_⟩
    have hL1 : L₀ ≤ L := (le_max_left _ _).trans hL
    have hL2 : 121+B ≤ L := (le_max_right _ _).trans hL
    have L0 : 0 < L := by omega
    have lp : (0:ℝ) < L := by exact_mod_cast L0
    have sB : K+20 ≤ √(L:ℝ) := by
      apply Real.le_sqrt_of_sq_le
      have : (B:ℝ) ≤ L := by exact_mod_cast (by omega : B ≤ L)
      linarith
    have a1 := Saddle.alpha_bounds.1
    change 1 ≤ Limit.alpha at a1
    have rs : √(L:ℝ)^2 = L := Real.sq_sqrt lp.le
    have r0 := Real.sqrt_nonneg (L:ℝ)
    rw [cwt_succ]
    have sub : near L ⊆ range (m+1) := by
      intro j hj
      have h2 := (abs_le.mp (mem_filter.mp hj).2).2
      have h3 := (abs_le.mp hm).1
      push_cast at h3
      have big : (K+20)*(L*√(L:ℝ)) ≤ Limit.alpha^2*(L:ℝ)^2 := by
        have : (K+20)*(L*√(L:ℝ)) ≤ L*(√(L:ℝ)^2) := by
          nlinarith only [mul_le_mul_of_nonneg_right sB (mul_nonneg lp.le r0)]
        rw [rs] at this
        nlinarith only [this,mul_le_mul_of_nonneg_right (show 1 ≤ Limit.alpha^2 by nlinarith only [a1]) (sq_nonneg (L:ℝ))]
      have c0 : 0 ≤ (c:ℝ)*(Limit.alpha^2*(L:ℝ)^2) := by positivity
      have : (j:ℝ) ≤ m := by linarith only [h2,h3,big,c0]
      exact mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast this))
    have each (j : ℕ) (hj : j ∈ near L) :
        wt L N j*(κ/((m:ℝ)+1)^4096) ≤ wt L N j*cwt (c+1) L N (m-j) := by
      refine mul_le_mul_of_nonneg_left ?_ (wt_nonneg L0 j)
      have jm : j ≤ m := by have := mem_range.mp (sub hj); omega
      have b := h L N (m-j) hL1 hN (by
        rw [Nat.cast_sub jm]
        have h2 := abs_le.mp (mem_filter.mp hj).2
        have h3 := abs_le.mp hm
        push_cast at h3 ⊢
        rw [abs_le]
        constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2])
      refine le_trans ?_ b
      apply div_le_div_of_nonneg_left k0.le (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      have : ((m-j:ℕ):ℝ) ≤ m := by exact_mod_cast Nat.sub_le _ _
      linarith
    have s := near_mass (N:=N) (by omega : 121 ≤ L) hN
    have q : 0 ≤ κ/((m:ℝ)+1)^4096 := by positivity
    calc κ/2/((m:ℝ)+1)^4096 = 1/2*(κ/((m:ℝ)+1)^4096) := by rw [div_right_comm,div_eq_inv_mul,one_div]
      _ ≤ (∑ j ∈ near L, wt L N j)*(κ/((m:ℝ)+1)^4096) := mul_le_mul_of_nonneg_right s q
      _ = ∑ j ∈ near L, wt L N j*(κ/((m:ℝ)+1)^4096) := sum_mul _ _ _
      _ ≤ ∑ j ∈ near L, wt L N j*cwt (c+1) L N (m-j) := sum_le_sum each
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun j _ _ => mul_nonneg (wt_nonneg L0 j)
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg (Z_nonneg L0 N) _) (exp_pos _).le))

end SignLaws.Colours
