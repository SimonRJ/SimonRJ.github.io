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

theorem paid_columns (hs : Setup.share = part) :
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

theorem regular_columns (hs : Setup.share = part) :
    ∀ᶠ n : ℕ in atTop, ∀ d M, Setup.scale d = lengthScale n → rt M = √(n:ℝ) →
      ∀ f, Profile n f → OPAC038.Tilt.ExactDegree.excluded n f = false →
        Sweep.Regular d M f := by
  filter_upwards [paid_columns hs,OPAC038.Tilt.ExactDegree.estimates] with n P E
  intro d M eq e f hf ok
  have reg : OPAC038.Tilt.ExactDegree.rejected n f = false := by
    simp only [OPAC038.Tilt.ExactDegree.excluded,Bool.or_eq_false_iff] at ok
    exact ok.1.1
  have g := E scales d eq f hf ok
  exact ⟨(OPAC038.Tilt.ExactDegree.clean f reg).1,
    ⟨g.cap,g.absent,g.abel,g.exactCenter,g.angular⟩,P M e f hf reg⟩

theorem sampling_at {d n : ℕ} (hd : 64 ≤ d) (eq : Setup.scale d = lengthScale n)
    (e : rt (Nat.sqrt n) = √(n:ℝ)) : Sampling d n (Nat.sqrt n) := by
  have hn : 0 < n := by
    by_contra! z
    have a := Setup.low d
    rw [eq,Nat.le_zero.mp z] at a
    have : 0 < 2^(8*d) := by positivity
    simp [lengthScale] at a
  have up := OPAC038.Tilt.ExactDegree.length_upper hn
  have lo := OPAC038.Tilt.ExactDegree.length_lower n
  have a := rt_low (Nat.sqrt n)
  have b := rt_high (Nat.sqrt n)
  rw [e] at a b
  have big : 2^(8*d) ≤ lengthScale n := eq ▸ Setup.low d
  have big' : 2^512 ≤ lengthScale n := (Nat.pow_le_pow_right (by decide) (by omega)).trans big
  have w : (lengthScale n:ℝ) ≤ 2*(Nat.sqrt n:ℝ)+2 := by linarith only [up,b]
  have w' : lengthScale n ≤ 2*Nat.sqrt n+2 := by exact_mod_cast w
  have t : 2^510 ≤ Nat.sqrt n := by
    have : 2^512 = 4*2^510 := by norm_num
    omega
  refine ⟨hd,?_,?_,?_,?_,Nat.sqrt_le n,?_,?_⟩
  · change OPAC038.Tilt.band _ _
    rw [show scale d = lengthScale n from eq]
    exact OPAC038.Tilt.ExactDegree.length_band n
  · rw [show scale d = lengthScale n from eq]; omega
  · rw [show scale d = lengthScale n from eq]
    have : (Nat.sqrt n:ℝ) ≤ 2*(lengthScale n:ℝ) := by linarith only [a,lo]
    have : Nat.sqrt n ≤ 2*lengthScale n := by exact_mod_cast this
    omega
  · refine le_trans ?_ t
    change 1000000000000000000 ≤ _
    exact (by norm_num : 1000000000000000000 ≤ 2^60).trans
      (Nat.pow_le_pow_right (by decide) (by decide))
  · have := Nat.lt_succ_sqrt n
    rw [Nat.succ_eq_add_one] at this
    nlinarith only [this]
  · rw [e,Real.sq_sqrt (Nat.cast_nonneg _)]

theorem setup_comparison (hs : Setup.share = part) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ u : ℕ in atTop, ∀ n, Setup.scale (index u) = lengthScale n →
      rt (Nat.sqrt n) = √(n:ℝ) → ∀ row, OPAC038.AllScale.Constructed gam n row →
      ∀ f, Profile n f → OPAC038.Tilt.ExactDegree.excluded n f = false →
        1 ≤ f 1 ∧ OPAC038.Limit.CentralComparison n row f ε := by
  obtain ⟨m,q,H⟩ := Torus.Iterated.Fitted.Outside.small_errors ε hε
  obtain ⟨b,C⟩ := eventually_atTop.1 ((regular_columns hs).and
    (OPAC038.AllScale.ready gam_pos gam_lt))
  filter_upwards [eventually_ge_atTop (Saddle.threshold+q+m+b+64)] with u hu
  intro n eq e row hr f hf ok
  have S := sampling_at (by unfold index; omega : 64 ≤ index u) eq e
  have sq : u ≤ Nat.sqrt n := by
    have a := (size_bracket S).1
    have c := Nat.lt_two_pow_self (n:=u)
    have d := Nat.pow_le_pow_right (by decide : 0 < 2) (by unfold index; omega : u ≤ 8*index u-3)
    omega
  have hn : Nat.sqrt n ≤ n := Nat.sqrt_le_self n
  obtain ⟨R,r⟩ := C n (by omega)
  have reg := R (index u) (Nat.sqrt n) eq e f hf ok
  obtain ⟨a,rfl,rfl,ha,rfl⟩ := Shift.sample_of_row (by omega : Saddle.threshold ≤ u) S r hr
  rw [← ha] at reg
  obtain ⟨X,p,x,y⟩ := H a (by omega) (by omega) f hf reg
  refine ⟨reg.singleton,X,p,?_,?_⟩
  · rw [abs_of_pos hε]; exact x
  · rw [abs_of_pos hε]; exact y

end Regular

/-- Any property of degrees that fails infinitely often fails along the
degrees attached to one admissible choice of scales and square roots. -/
theorem select (γ : ℝ) (hg : 0 < γ) (hu : γ < 1) (P : ℕ → Prop)
    (h : ∀ S : Setup, S.γ = γ → S.share = part → ∀ᶠ u : ℕ in atTop, ∀ n,
      S.scale (index u) = lengthScale n → S.root (Nat.sqrt n) = √(n:ℝ) → P n) :
    ∀ᶠ n in atTop, P n := by
  classical
  -- one failing degree for each integer part of its square root
  have pick (M : ℕ) : ∃ n, Nat.sqrt n = M ∧ ((∃ k, Nat.sqrt k = M ∧ ¬ P k) → ¬ P n) := by
    by_cases e : ∃ k, Nat.sqrt k = M ∧ ¬ P k
    · obtain ⟨k,a,b⟩ := e
      exact ⟨k,a,fun _ => b⟩
    · exact ⟨M*M,Nat.sqrt_eq M,fun z => (e z).elim⟩
  choose N hN hP using pick
  let bad (d M : ℕ) := 2^(8*d) ≤ lengthScale (N M) ∧
    lengthScale (N M) ≤ 2^(8*d+d/100) ∧ ¬ P (N M)
  have choose_scale (d : ℕ) : ∃ y : ℕ, 2^(8*d) ≤ y ∧ y ≤ 2^(8*d+d/100) ∧
      ((∃ M, bad d M) → ∃ M, y = lengthScale (N M) ∧ ¬ P (N M)) := by
    by_cases e : ∃ M, bad d M
    · obtain ⟨M,lo,hi,w⟩ := e
      exact ⟨_,lo,hi,fun _ => ⟨M,rfl,w⟩⟩
    · exact ⟨2^(8*d),le_rfl,Nat.pow_le_pow_right (by decide) (by omega),fun z => (e z).elim⟩
  choose scale bounds using choose_scale
  let S : Setup :=
    { γ := γ, pos := hg, lt := hu, scale := scale
      low := fun d => (bounds d).1
      high := fun d => (bounds d).2.1
      root := fun M => √(N M:ℝ)
      root_low := fun M => by
        apply Real.le_sqrt_of_sq_le
        have a := Nat.sqrt_le' (N M)
        rw [hN] at a
        exact_mod_cast a
      root_high := fun M => by
        rw [Real.sqrt_le_left (by positivity)]
        have a := (Nat.lt_succ_sqrt' (N M)).le
        rw [hN] at a
        exact_mod_cast a
      share := part
      share_pos := part_pos
      share_le := min_le_right _ _ }
  obtain ⟨b,H⟩ := eventually_atTop.1 (h S rfl rfl)
  have L := OPAC038.Tilt.ExactDegree.length_atTop
  have sq : Tendsto Nat.sqrt atTop atTop := by
    apply tendsto_atTop.2
    intro c
    filter_upwards [eventually_ge_atTop (c*c)] with n hn
    exact Nat.le_sqrt.mpr hn
  have back : Tendsto N atTop atTop := by
    apply tendsto_atTop.2
    intro c
    filter_upwards [eventually_ge_atTop c] with M hM
    exact hM.trans ((hN M).symm.le.trans (Nat.sqrt_le_self _))
  filter_upwards [(L.comp (back.comp sq)).eventually
    (eventually_ge_atTop (2^(32768*(b+800))))] with n hn
  obtain ⟨u,ub,lo,hi⟩ := OPAC038.Tilt.ExactDegree.cover_large_scale b _ hn
  by_contra w
  have w' : ¬ P (N (Nat.sqrt n)) := hP _ ⟨n,rfl,w⟩
  obtain ⟨M,eq,v⟩ := (bounds (index u)).2.2 ⟨Nat.sqrt n,lo,hi,w'⟩
  refine v (H u ub (N M) eq ?_)
  change √(N (Nat.sqrt (N M)):ℝ) = _
  rw [hN]

theorem central (γ : ℝ) (hg : 0 < γ) (hu : γ < 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ row, OPAC038.AllScale.Constructed γ n row →
      ∀ f, Profile n f → OPAC038.Tilt.ExactDegree.excluded n f = false →
        1 ≤ f 1 ∧ OPAC038.Limit.CentralComparison n row f ε := by
  apply select γ hg hu
  intro S hγ hs
  subst hγ
  exact @setup_comparison S hs ε hε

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
