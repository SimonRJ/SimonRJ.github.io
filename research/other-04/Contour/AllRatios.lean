import Contour.AllIntegralErrors
import Contour.SectionRows
import AllFlexColumns
import AllFlexSelectSampling
import AllProfilePair
import AllComparison
import AllFlexDiagonal
import AllScaleRows

/-! The uniform comparison for the rows of Section 2 at every fixed ratio
below one and every large degree. A failing sequence of degrees supplies the
integer scales and the real square roots, so the contour estimates apply to
exactly those degrees. -/
noncomputable section
open Real Filter Topology
namespace Contour.AllRatios
open Tilt Tilt.Sweep Tilt.Growth
open OPAC038 (Profile)
open OPAC038.WindowLaw (rank)
open OPAC038.Tilt.ExactDegree (lengthScale)

/-- The part of the retained surplus fixed once and for all. -/
def part : ℝ := min (min (1/16) OPAC038.Tilt.ExactDegree.bandFactor) (1/10^16)

/-- The scale of all colours together: every colour gets the scale of its fair share. -/
def colScale (c n : ℕ) : ℕ := c*lengthScale (n/c)

theorem colScale_one (n : ℕ) : colScale 1 n = lengthScale n := by simp [colScale]

theorem part_pos : 0 < part :=
  lt_min (lt_min (by norm_num) OPAC038.Tilt.ExactDegree.bandFactor_pos) (by norm_num)

section Regular
variable [Setup]

/-- The angular ratio lies strictly between the rank ratio and one. -/
def upper : ℝ := gam + slk/2
theorem upper_pos : 0 < upper := by unfold upper; linarith only [gam_pos,slk_pos]
theorem upper_lt : upper < 1 := by unfold upper slk; linarith only [gam_lt]
theorem upper_tol : OPAC038.Tilt.ExactDegree.tolerance upper = tol := by
  unfold OPAC038.Tilt.ExactDegree.tolerance upper tol slk; ring

def bigRank (n : ℕ) : ℕ := ⌈√(upper/OPAC038.Limit.alpha*√(n:ℝ))⌉₊

theorem bigRank_limit : Tendsto (fun n => (bigRank n:ℝ)^2/√(n:ℝ)) atTop
    (𝓝 (upper/OPAC038.Limit.alpha)) := by
  let c := upper/OPAC038.Limit.alpha
  have hc : 0 < c := div_pos upper_pos OPAC038.Limit.alpha_pos
  have g := OPAC038.Limit.grow_sqrt
  have q : Tendsto (fun n : ℕ => (√(√(n:ℝ)))⁻¹) atTop (𝓝 0) := by
    apply Tendsto.inv_tendsto_atTop
    apply tendsto_atTop.2
    intro b
    filter_upwards [g.eventually (eventually_ge_atTop (b^2))] with n hn
    exact (le_abs_self b).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hn)
  have u : Tendsto (fun n : ℕ => (√c+(√(√(n:ℝ)))⁻¹)^2) atTop (𝓝 c) := by
    have := (q.const_add (√c)).pow 2
    rwa [add_zero,Real.sq_sqrt hc.le] at this
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have s : 0 < √(n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
    rw [le_div_iff₀ s]
    have b := Nat.le_ceil (√(c*√(n:ℝ)))
    have d := pow_le_pow_left₀ (Real.sqrt_nonneg _) b 2
    rwa [Real.sq_sqrt (by positivity)] at d
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have s : 0 < √(n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
    have t : 0 < √(√(n:ℝ)) := Real.sqrt_pos.2 s
    have b := (Nat.ceil_lt_add_one (Real.sqrt_nonneg (c*√(n:ℝ)))).le
    have d := pow_le_pow_left₀ (Nat.cast_nonneg _) b 2
    rw [div_le_iff₀ s]
    refine d.trans (le_of_eq ?_)
    rw [Real.sqrt_mul hc.le]
    calc (√c*√√(n:ℝ)+1)^2 = ((√c+(√√(n:ℝ))⁻¹)*√√(n:ℝ))^2 := by
          rw [add_mul,inv_mul_cancel₀ t.ne']
      _ = _ := by rw [mul_pow,Real.sq_sqrt s.le]

theorem bigRank_ge {r n M : ℕ} (e : rt M = √(n:ℝ)) (h : Cap r M) : r ≤ bigRank n := by
  have a : (r:ℝ) ≤ √(upper/OPAC038.Limit.alpha*√(n:ℝ)) := by
    apply Real.le_sqrt_of_sq_le
    refine h.trans ?_
    rw [e]
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    change (gam+slk/4)/Saddle.alpha ≤ upper/Saddle.alpha
    apply div_le_div_of_nonneg_right _ Saddle.alpha_pos.le
    unfold upper
    linarith only [slk_pos]
  exact_mod_cast a.trans (Nat.le_ceil _)

theorem paid_columns (hc : col = 1) (hs : Setup.share = part) :
    ∀ᶠ n : ℕ in atTop, ∀ M, rt M = √(n:ℝ) → ∀ f, Profile n f →
      OPAC038.Tilt.ExactDegree.rejected n f = false → Paid M f := by
  filter_upwards [OPAC038.Tilt.ExactDegree.pair_uniform upper_pos upper_lt bigRank bigRank_limit,
    eventually_gt_atTop (0:ℕ)] with n H hn
  intro M e f hf ok r hr rank x t b R z S xl xh lo hi sep cap pr ref band
  have one : 1 ≤ √(n:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have cut : standard M = OPAC038.Tilt.ExactDegree.lowEnd n := by
    unfold standard OPAC038.Tilt.ExactDegree.lowEnd
    rw [e]
  have v := H f hf ok ((rt M)^x) t b R
    (by rw [e]; exact rpow_le_rpow_of_exponent_le one xl)
    (by rw [e]; exact rpow_le_rpow_of_exponent_le one xh)
    (by linarith only [lo]) hi (by rw [upper_tol]; exact sep) cap pr S
    (by
      intro k kl ku
      rw [← cut] at ku
      obtain ⟨p,q⟩ := ref k kl ku
      refine ⟨p,q.trans ?_⟩
      rw [upper_tol]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast bigRank_ge e rank)
        (by linarith only [tol_pos]))
    (by
      intro k kl ku ka kb
      rw [← cut] at ku
      exact band k kl ku ka kb) z
  rw [← cut,upper_tol,← e] at v
  refine le_trans (add_le_add_left ?_ _) v
  change tol*Setup.share*_ ≤ _
  apply mul_le_mul_of_nonneg_right
  · unfold OPAC038.Tilt.ExactDegree.paymentFactor
    apply mul_le_mul_of_nonneg_left _ tol_pos.le
    rw [hs]
    exact min_le_left _ _
  · have a : 0 ≤ OPAC038.Tilt.Sweep.V z ((rt M)^x) := Real.log_nonneg (by
      linarith only [show 0 ≤ ‖z.val-1‖^2/((rt M)^x)^2 by positivity])
    have b : 0 ≤ OPAC038.Tilt.Sweep.U z ((rt M)^x) := le_min zero_le_one (by positivity)
    have c : 0 ≤ rt M/R^2 := div_nonneg (rt_nonneg M) (sq_nonneg R)
    exact add_nonneg a (mul_nonneg c b)

/-- The scale function of the setup in the notation of OPAC-038. -/
def scales : OPAC038.Tilt.ScaleData := ⟨Setup.scale,Setup.low,Setup.high⟩

theorem colMean_one (hc : col = 1) (L j : ℕ) : colMean L j = OPAC038.Tilt.partialMean L j := by
  unfold colMean OPAC038.Tilt.partialMean
  simp only [hc,Nat.cast_one,one_mul]

theorem regular_columns (hc : col = 1) (hs : Setup.share = part) :
    ∀ᶠ n : ℕ in atTop, ∀ d M, Setup.scale d = lengthScale n → rt M = √(n:ℝ) →
      (1024*col)^4 ≤ d → ∀ f, Profile n f → OPAC038.Tilt.ExactDegree.excluded n f = false →
        Sweep.Regular d M f := by
  filter_upwards [paid_columns hc hs,OPAC038.Tilt.ExactDegree.estimates] with n P E
  intro d M eq e wd f hf ok
  have reg : OPAC038.Tilt.ExactDegree.rejected n f = false := by
    simp only [OPAC038.Tilt.ExactDegree.excluded,Bool.or_eq_false_iff] at ok
    exact ok.1.1
  have g := E scales d eq f hf ok
  exact ⟨(OPAC038.Tilt.ExactDegree.clean f reg).1,
    ⟨wd,by rw [hc]; exact one_dvd _,g.cap,g.absent,
      fun j a b => by rw [colMean_one hc]; exact g.exactCenter j a b,
      fun z s a b => g.angular z s a (by rwa [hc,one_mul] at b)⟩,P M e f hf reg⟩

theorem sampling_at {d n : ℕ} (wd : (1024*col)^4 ≤ d) (eq : Setup.scale d = colScale col n)
    (e : rt (Nat.sqrt (col*n)) = √((col:ℝ)*n)) : Sampling d n (Nat.sqrt (col*n)) := by
  have c0 := col_pos
  have cr : (0:ℝ) < col := by exact_mod_cast c0
  have hd : 64 ≤ d := le_trans ((by norm_num : 64 ≤ 1024^4).trans
    (Nat.pow_le_pow_left (by omega : 1024 ≤ 1024*col) 4)) wd
  have cd : 4096*col ≤ d := col_wide wd
  have big : 2^(8*d) ≤ scale d := scale_low d
  have cs : 2^500*col ≤ scale d := by
    refine le_trans ?_ big
    refine (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n:=col)).le).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have cs' : (2:ℝ)^500*col ≤ scale d := by exact_mod_cast cs
  have num : (10:ℝ)^20 ≤ 2^500 := (by norm_num : (10:ℝ)^20 ≤ 2^70).trans
    (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have cs2 : (10:ℝ)^20*col ≤ scale d := (mul_le_mul_of_nonneg_right num cr.le).trans cs'
  -- the exact root and the integer scale
  let y := √((col:ℝ)*n)
  have ys : y^2 = (col:ℝ)*n := Real.sq_sqrt (by positivity)
  have y0 : 0 ≤ y := Real.sqrt_nonneg _
  let w := √(((n/col:ℕ):ℝ))
  have ws : w^2 = ((n/col:ℕ):ℝ) := Real.sq_sqrt (by positivity)
  have w0 : 0 ≤ w := Real.sqrt_nonneg _
  have nl : (col:ℝ)*((n/col:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n col
  have nu : (n:ℝ) ≤ (col:ℝ)*(((n/col:ℕ):ℝ)+1) := by
    exact_mod_cast (Nat.lt_mul_div_succ n c0).le
  have lo : col*w ≤ y := by
    apply le_of_sq_le_sq _ y0
    rw [mul_pow,ws,ys]
    linarith only [mul_le_mul_of_nonneg_left nl cr.le]
  have hi : y ≤ col*(w+1) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,ys]
    have a := mul_le_mul_of_nonneg_left nu cr.le
    have b : ((n/col:ℕ):ℝ)+1 ≤ (w+1)^2 := by rw [← ws]; linarith only [w0]
    linarith only [a,mul_le_mul_of_nonneg_left b (sq_nonneg (col:ℝ))]
  have ap := Saddle.alpha_pos
  have a1 := Saddle.alpha_bounds.1
  have a2 := Saddle.alpha_bounds.2
  have sc : (scale d:ℝ) = col*(lengthScale (n/col):ℝ) := by
    rw [show scale d = colScale col n from eq,colScale,Nat.cast_mul]
  have lb := OPAC038.Tilt.ExactDegree.length_bounds (n/col)
  change w/Saddle.alpha ≤ _ ∧ _ < w/Saddle.alpha+1 at lb
  have s1 : (scale d:ℝ) ≤ y/Saddle.alpha+col := by
    rw [sc]
    have a := mul_le_mul_of_nonneg_left lb.2.le cr.le
    have b := div_le_div_of_nonneg_right lo ap.le
    linarith only [a,b,(by ring : (col:ℝ)*(w/Saddle.alpha+1) = col*w/Saddle.alpha+col)]
  have s2 : y/Saddle.alpha-col ≤ (scale d:ℝ) := by
    rw [sc]
    have a := mul_le_mul_of_nonneg_left lb.1 cr.le
    have b := div_le_div_of_nonneg_right hi ap.le
    have c := div_le_self cr.le a1
    linarith only [a,b,c,(by ring : (col:ℝ)*(w+1)/Saddle.alpha = col*(w/Saddle.alpha)+col/Saddle.alpha)]
  have c1 := col_one
  have ya : y/Saddle.alpha ≤ y := div_le_self y0 a1
  have yb : 25/36*y ≤ y/Saddle.alpha := by
    rw [le_div_iff₀ ap]
    linarith only [mul_le_mul_of_nonneg_left a2 y0]
  have sy : (scale d:ℝ) ≤ 11/10*y := by linarith only [s1,ya,cs2,c1]
  have ys' : 69/100*y ≤ (scale d:ℝ) := by linarith only [s2,yb,cs2,c1]
  have yl : (10:ℝ)^19 ≤ y := by linarith only [sy,cs2,c1]
  have a := rt_low (Nat.sqrt (col*n))
  have b := rt_high (Nat.sqrt (col*n))
  rw [e] at a b
  change _ ≤ y at a
  change y ≤ _ at b
  have cn : ((col*n:ℕ):ℝ) = y^2 := by rw [ys]; push_cast; rfl
  refine ⟨hd,wd,⟨?_,?_⟩,?_,?_,?_,Nat.sqrt_le _,?_,?_,?_⟩
  · have : (scale d:ℝ)^2 ≤ 16*((col*n:ℕ):ℝ) := by
      rw [cn]
      have := pow_le_pow_left₀ (Nat.cast_nonneg _) sy 2
      nlinarith only [this,sq_nonneg y]
    exact_mod_cast this
  · have : ((col*n:ℕ):ℝ) ≤ 8*(scale d:ℝ)^2 := by
      rw [cn]
      have := pow_le_pow_left₀ (by positivity) ys' 2
      nlinarith only [this,sq_nonneg y]
    exact_mod_cast this
  · exact_mod_cast (by linarith only [sy,b,yl] : (scale d:ℝ) ≤ 5*(Nat.sqrt (col*n):ℝ))
  · exact_mod_cast (by linarith only [ys',a,yl] : (Nat.sqrt (col*n):ℝ) ≤ 4*(scale d:ℝ))
  · have : (10:ℝ)^18 ≤ (Nat.sqrt (col*n):ℝ) := by linarith only [b,yl]
    have : 10^18 ≤ Nat.sqrt (col*n) := by exact_mod_cast this
    exact le_trans (by change 1000000000000000000 ≤ _; norm_num) this
  · have := Nat.lt_succ_sqrt (col*n)
    rw [Nat.succ_eq_add_one] at this
    nlinarith only [this]
  · rw [e]; exact ys
  · rw [e,abs_le]
    change -((col:ℝ)+1) ≤ _ - y/Saddle.alpha ∧ _ - y/Saddle.alpha ≤ _
    constructor
    · linarith only [s2]
    · linarith only [s1]

end Regular

/-- A test on cycle types which gives all the estimates of the contour argument
when `c` colours are present. -/
def Supply (c : ℕ) (G : ℕ → (ℕ → ℕ) → Prop) : Prop :=
  ∀ S : Setup, S.col = c → S.share = part/(c:ℝ)^4 → ∀ᶠ n : ℕ in atTop, ∀ d M,
    S.scale d = colScale c n → S.root M = √((c:ℝ)*n) → (1024*c)^4 ≤ d →
      ∀ f, Profile n f → G n f → @Sweep.Regular S d M f

/-- The columns that remain for ordinary partitions. -/
def Kept (n : ℕ) (f : ℕ → ℕ) : Prop := OPAC038.Tilt.ExactDegree.excluded n f = false

theorem supply_one : Supply 1 Kept := by
  intro S hc hs
  have hs' : S.share = part := by rw [hs]; simp
  filter_upwards [@regular_columns S hc hs'] with n H
  intro d M eq e wd f hf ok
  rw [colScale_one] at eq
  rw [Nat.cast_one,one_mul] at e
  exact H d M eq e (by rw [show @col S = 1 from hc]; exact wd) f hf ok

theorem expand_columns {c : ℕ} (hc : 0 < c) : Tendsto (fun n : ℕ => c*n) atTop atTop :=
  tendsto_atTop.2 fun b => by
    filter_upwards [eventually_ge_atTop b] with n hn
    exact hn.trans (Nat.le_mul_of_pos_left n hc)

section Uniform
variable [Setup]

theorem setup_sample {c : ℕ} {G : ℕ → (ℕ → ℕ) → Prop} (sup : Supply c G) (hc : col = c)
    (hs : Setup.share = part/(c:ℝ)^4) (m q : ℕ) :
    ∀ᶠ u : ℕ in atTop, ∀ n, Setup.scale (index u) = colScale c n →
      rt (Nat.sqrt (c*n)) = √((c:ℝ)*n) → ∀ row, Shift.Constructed c gam n row →
      ∀ f, Profile n f → G n f → ∃ a : Shift.Sample, a.u = u ∧ a.n = n ∧ a.row = row ∧
        a.M = Nat.sqrt (c*n) ∧ m ≤ a.M ∧ q ≤ a.u ∧ Sweep.Regular (index a.u) a.M f := by
  subst hc
  obtain ⟨b,C⟩ := eventually_atTop.1 ((sup _ rfl hs).and
    ((expand_columns col_pos).eventually (OPAC038.AllScale.ready gam_pos gam_lt)))
  filter_upwards [eventually_ge_atTop (Saddle.threshold+q+m+col*b+64+(1024*col)^4)] with u hu
  intro n eq e row hr f hf ok
  have wd : (1024*col)^4 ≤ index u := by unfold index; omega
  have S := sampling_at wd eq e
  have sq : u ≤ Nat.sqrt (col*n) := by
    have a := (size_bracket S).1
    have c := Nat.lt_two_pow_self (n:=u)
    have d := Nat.pow_le_pow_right (by decide : 0 < 2) (by unfold index; omega : u ≤ 8*index u-3)
    omega
  have hn : Nat.sqrt (col*n) ≤ col*n := Nat.sqrt_le_self _
  obtain ⟨R,r⟩ := C n (Nat.le_of_mul_le_mul_left (by omega : col*b ≤ col*n) col_pos)
  have reg := R (index u) (Nat.sqrt (col*n)) eq e wd f hf ok
  obtain ⟨a,x,y,ha,z⟩ := Shift.sample_of_row (by omega : Saddle.threshold ≤ u) S r hr
  refine ⟨a,x,y,z,ha,by omega,by omega,?_⟩
  rw [ha,x]
  exact reg

theorem setup_rows {c : ℕ} (hc : col = c) :
    ∀ᶠ u : ℕ in atTop, ∀ n, Setup.scale (index u) = colScale c n →
      rt (Nat.sqrt (c*n)) = √((c:ℝ)*n) → ∃ row, Shift.Constructed c gam n row ∧
        OPAC038.Reduction.Valid n row ∧ row.getLast? = some 1 := by
  subst hc
  filter_upwards [eventually_ge_atTop (Saddle.threshold+(1024*col)^4)] with u hu n eq e
  exact Shift.row_exists (by omega) (sampling_at (by unfold index; omega) eq e)

theorem setup_comparison (hc : col = 1) (hs : Setup.share = part) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ u : ℕ in atTop, ∀ n, Setup.scale (index u) = colScale 1 n →
      rt (Nat.sqrt (1*n)) = √(((1:ℕ):ℝ)*n) → ∀ row, OPAC038.AllScale.Constructed gam n row →
      ∀ f, Profile n f → OPAC038.Tilt.ExactDegree.excluded n f = false →
        1 ≤ f 1 ∧ OPAC038.Limit.CentralComparison n row f ε := by
  obtain ⟨m,q,H⟩ := Torus.Iterated.Fitted.Outside.small_errors ε hε
  filter_upwards [setup_sample supply_one hc (by rw [hs]; simp) m q] with u U
  intro n eq e row hr f hf ok
  obtain ⟨a,rfl,rfl,rfl,-,hm,hq,reg⟩ := U n eq e row ((Shift.constructed_one _ _ _).mpr hr) f hf ok
  obtain ⟨X,p,x,y⟩ := H a hm hq f hf reg
  rw [hc,Nat.cast_one,one_mul] at y
  refine ⟨reg.singleton,X,p,?_,?_⟩
  · rw [abs_of_pos hε]; exact x
  · rw [abs_of_pos hε]; exact y

end Uniform

theorem colScale_atTop {c : ℕ} (hc : 0 < c) : Tendsto (colScale c) atTop atTop := by
  have d : Tendsto (fun n : ℕ => n/c) atTop atTop := Nat.tendsto_div_const_atTop hc.ne'
  exact (expand_columns hc).comp (OPAC038.Tilt.ExactDegree.length_atTop.comp d)

/-- Any property of degrees that fails infinitely often fails along the
degrees attached to one admissible choice of scales and square roots. -/
theorem select (c : ℕ) (hc : 0 < c) (γ : ℝ) (hg : 0 < γ) (hu : γ < 1) (P : ℕ → Prop)
    (h : ∀ S : Setup, S.γ = γ → S.col = c → S.share = part/(c:ℝ)^4 → ∀ᶠ u : ℕ in atTop, ∀ n,
      S.scale (index u) = colScale c n → S.root (Nat.sqrt (c*n)) = √((c:ℝ)*n) → P n) :
    ∀ᶠ n in atTop, P n := by
  classical
  have c1 : (1:ℝ) ≤ c := by exact_mod_cast hc
  let Fail (M k : ℕ) := Nat.sqrt (c*k) = M ∧ ¬ P k
  -- one failing degree for each integer part of the square root
  have pick (M : ℕ) : ∃ y k : ℕ, Nat.sqrt y = M ∧ ((∃ k, Fail M k) → Fail M k ∧ y = c*k) := by
    by_cases e : ∃ k, Fail M k
    · obtain ⟨k,a⟩ := e
      exact ⟨c*k,k,a.1,fun _ => ⟨a,rfl⟩⟩
    · exact ⟨M*M,0,Nat.sqrt_eq M,fun z => (e z).elim⟩
  choose Y K hY hK using pick
  let bad (d M : ℕ) := 2^(8*d) ≤ colScale c (K M) ∧
    colScale c (K M) ≤ 2^(8*d+d/100) ∧ Fail M (K M)
  have choose_scale (d : ℕ) : ∃ y : ℕ, 2^(8*d) ≤ y ∧ y ≤ 2^(8*d+d/100) ∧
      ((∃ M, bad d M) → ∃ M, y = colScale c (K M) ∧ Fail M (K M)) := by
    by_cases e : ∃ M, bad d M
    · obtain ⟨M,lo,hi,w⟩ := e
      exact ⟨_,lo,hi,fun _ => ⟨M,rfl,w⟩⟩
    · exact ⟨2^(8*d),le_rfl,Nat.pow_le_pow_right (by decide) (by omega),fun z => (e z).elim⟩
  choose scale bounds using choose_scale
  let S : Setup :=
    { γ := γ, pos := hg, lt := hu, scale := scale
      low := fun d => (bounds d).1
      high := fun d => (bounds d).2.1
      root := fun M => √(Y M:ℝ)
      root_low := fun M => by
        apply Real.le_sqrt_of_sq_le
        have a := Nat.sqrt_le' (Y M)
        rw [hY] at a
        exact_mod_cast a
      root_high := fun M => by
        rw [Real.sqrt_le_left (by positivity)]
        have a := (Nat.lt_succ_sqrt' (Y M)).le
        rw [hY] at a
        exact_mod_cast a
      col := c
      col_pos := hc
      share := part/(c:ℝ)^4
      share_pos := div_pos part_pos (by positivity)
      share_le := by
        rw [div_mul_cancel₀ _ (by positivity)]
        exact min_le_right _ _ }
  obtain ⟨b,H⟩ := eventually_atTop.1 (h S rfl rfl rfl)
  obtain ⟨B,hB⟩ := eventually_atTop.1 ((colScale_atTop hc).eventually
    (eventually_ge_atTop (2^(32768*(b+800)))))
  filter_upwards [eventually_ge_atTop ((c*(B+1))*(c*(B+1)))] with n hn
  by_contra w
  let M := Nat.sqrt (c*n)
  obtain ⟨f,yk⟩ := hK M ⟨n,rfl,w⟩
  have big : B ≤ K M := by
    have m : c*(B+1) ≤ M := Nat.le_sqrt.mpr (hn.trans (Nat.le_mul_of_pos_left n hc))
    have q : M ≤ c*K M := by
      have := Nat.sqrt_le_self (Y M)
      rwa [hY,yk] at this
    have := Nat.le_of_mul_le_mul_left (m.trans q) hc
    omega
  obtain ⟨u,ub,lo,hi⟩ := OPAC038.Tilt.ExactDegree.cover_large_scale b _ (hB _ big)
  obtain ⟨M',eq,v⟩ := (bounds (index u)).2.2 ⟨M,lo,hi,f⟩
  refine v.2 (H u ub (K M') eq ?_)
  change √(Y (Nat.sqrt (c*K M')):ℝ) = _
  rw [v.1,(hK M' ⟨_,v⟩).2]
  push_cast
  rfl

/-- For every number of colours and every large degree the rows exist. -/
theorem rows_exist {c : ℕ} (hc : 0 < c) (γ : ℝ) (hg : 0 < γ) (hu : γ < 1) :
    ∀ᶠ n in atTop, ∃ row, Shift.Constructed c γ n row ∧ OPAC038.Reduction.Valid n row ∧
      row.getLast? = some 1 := by
  apply select c hc γ hg hu
  intro S hγ h _
  subst hγ
  exact @setup_rows S c h

theorem central (γ : ℝ) (hg : 0 < γ) (hu : γ < 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ row, OPAC038.AllScale.Constructed γ n row →
      ∀ f, Profile n f → OPAC038.Tilt.ExactDegree.excluded n f = false →
        1 ≤ f 1 ∧ OPAC038.Limit.CentralComparison n row f ε := by
  apply select 1 one_pos γ hg hu
  intro S hγ hc hs
  subst hγ
  exact @setup_comparison S hc (by rw [hs]; simp) ε hε

/-- Proposition 2 for every fixed ratio strictly between zero and one, with
the rows, the rounding and the exceptional columns of Section 2. -/
theorem proposition_two : OPAC038.Limit.PropositionTwo := by
  intro γ hg hu
  obtain ⟨e,spec,_⟩ := OPAC038.AllScale.rows γ hg hu
  refine ⟨e,spec,?_⟩
  obtain ⟨ε,r,small,H⟩ := OPAC038.Tilt.ExactDegree.choose_rows
    (fun n ε _ => ∀ f, Profile n f → OPAC038.Tilt.ExactDegree.excluded n f = false →
      1 ≤ f 1 ∧ OPAC038.Limit.CentralComparison n (e n) f ε)
    (fun ε hε => by
      filter_upwards [central γ hg hu ε hε,spec] with n a b
      exact ⟨[],fun f hf ok => a _ b.1 f hf ok⟩)
  exact ⟨OPAC038.Tilt.ExactDegree.excluded,ε,OPAC038.Tilt.ExactDegree.excluded_rare,small,
    H.mono fun n a => a.2⟩

end Contour.AllRatios
