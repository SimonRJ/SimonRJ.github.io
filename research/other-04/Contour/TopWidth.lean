import Contour.FittedQuantifiers

/-! Top block angular scale for the fitted profiles. The moment is the
difference of the empirical second moments up to the support cutoff and
the low-frequency endpoint. There is no contribution of the removed
singleton in the high band. -/
noncomputable section
variable [Contour.Tilt.Setup]
open Real Finset
namespace Contour.Torus.Iterated.Fitted.Outside
open OPAC038 OPAC038.Torus OPAC038.Torus.Iterated OPAC038.Torus.Iterated.Fitted OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep Tilt.Growth Tilt.Moments

variable {a : Sample} {f : ℕ → ℕ}

/-- Sum of k² f(k) over the actual high band. -/
def topMoment (a : Sample) (f : ℕ → ℕ) : ℝ :=
  empirical 1 (cutoff (index a.u)) f - empirical 1 (standard a.M) f

def topTau (a : Sample) (f : ℕ → ℕ) := (N a : ℝ) / √(topMoment a f)
def topTurns (a : Sample) (f : ℕ → ℕ) := topTau a f / (2*π)

theorem band_in_support (a : Sample) : standard a.M ≤ cutoff (index a.u) := by
  have S := a.S
  have z := (cutoffs S (standard_range (big_M S))).2
  have := Outlier.room S.big
  omega

theorem topMoment_sum (a : Sample) (f : ℕ → ℕ) :
    topMoment a f = ∑ k ∈ Outlier.band (index a.u) (standard a.M), (k:ℝ)^2 * f k := by
  unfold topMoment empirical Outlier.band
  rw [← Finset.sum_Ico_add',← Finset.sum_Ico_eq_sub _ (band_in_support a)]
  apply Finset.sum_congr rfl
  intro k hk
  push_cast
  ring

theorem topMoment_bounds (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f) :
    (rt a.M)^3 / 262144 ≤ (col:ℝ)^2 * topMoment a f ∧
      (col:ℝ)^2 * topMoment a f ≤ 12500 * (rt a.M)^3 := by
  have S := a.S
  have z := (cutoffs S (standard_range (big_M S))).2
  have b := high_floor S hf reg.estimates (j:=standard a.M) (by omega)
  have e := pow_le_pow_left₀ (rt_nonneg a.M)
    (show (rt a.M) ≤ 4*scale (index a.u) from S.rt_upper) 3
  have p := moment_bound S.big reg.estimates (m:=1) (by decide)
  norm_num at p
  have c := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) (scale (index a.u)))
      (show (scale (index a.u):ℝ) ≤ 5*rt a.M from S.rt_lower) 3
  have nn : 0 ≤ empirical 1 (standard a.M) f := by
    unfold empirical
    exact sum_nonneg fun _ _ => by positivity
  unfold topMoment
  constructor
  · linarith only [b,e]
  · linarith only [p,c,mul_nonneg (sq_nonneg (col:ℝ)) nn,show 0 ≤ (rt a.M)^3 by positivity]

theorem topMoment_pos (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f) :
    0 < topMoment a f := by
  have mp : 0 < a.M := by have := big_M a.S; omega
  have rt_mp := rt_pos mp
  exact pos_of_mul_pos_right (lt_of_lt_of_le (by positivity : 0 < (rt a.M)^3/262144)
    (topMoment_bounds hf reg).1) (sq_nonneg _)

theorem topMoment_upper (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f) :
    topMoment a f ≤ 12500 * (rt a.M)^3 :=
  (le_mul_of_one_le_left (topMoment_pos hf reg).le (one_le_pow₀ col_one)).trans
    (topMoment_bounds hf reg).2

theorem top_high_energy (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f) (R : ℝ) :
    Outlier.energy (index a.u) (standard a.M) f (topTurns a f * R) =
      (N a : ℝ)^2 * R^2 := by
  have hp := topMoment_pos hf reg
  rw [Outlier.energy_eq (band_in_support a)]
  change (2*π*(topTurns a f * R))^2 * topMoment a f = _
  rw [topTurns,topTau,← mul_assoc, mul_div_cancel₀ _ (by positivity : 2*π ≠ (0:ℝ)),
    mul_pow,div_pow,sq_sqrt hp.le]
  field_simp

def topFactor (a : Sample) (f : ℕ → ℕ) : ℝ :=
  ((rt a.M)*√(rt a.M)) / (col*√(topMoment a f)*(2*π))

theorem topFactor_bounds (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f) :
    1/1024 ≤ topFactor a f ∧ topFactor a f ≤ 512 := by
  have hm := topMoment_pos hf reg
  have mp : 0 < (rt a.M) := rt_pos (by have := big_M a.S;omega)
  obtain ⟨hl,hu⟩ := topMoment_bounds hf reg
  have q : ((rt a.M)*√(rt a.M))^2 = (rt a.M)^3 := by
    rw [mul_pow,sq_sqrt mp.le]
    ring
  have cp : (0:ℝ) < col := by exact_mod_cast col_pos
  have l : (rt a.M)*√(rt a.M) ≤ 512 * (col*√(topMoment a f)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [q,mul_pow,mul_pow (col:ℝ),sq_sqrt hm.le]
    linarith only [hl]
  have u : col*√(topMoment a f) ≤ 128 * ((rt a.M)*√(rt a.M)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow (col:ℝ),sq_sqrt hm.le,mul_pow 128,q]
    linarith only [hu,show 0 ≤ (rt a.M)^3 by positivity]
  have one : 1 ≤ π := by
    have a0 := Saddle.alpha_bounds.1
    rw [Saddle.alpha,le_div_iff₀ (by positivity)] at a0
    have b : 1 ≤ √6 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    linarith only [a0,b]
  unfold topFactor
  constructor
  · rw [le_div_iff₀ (by positivity)]
    linarith only [u,mul_le_mul_of_nonneg_left pi_le_four (mul_nonneg cp.le (sqrt_nonneg (topMoment a f)))]
  · rw [div_le_iff₀ (by positivity)]
    linarith only [l,mul_le_mul_of_nonneg_left (show 1 ≤ 2*π by linarith only [one])
      (mul_nonneg cp.le (sqrt_nonneg (topMoment a f)))]

theorem topTurns_radius (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f) (R : ℝ) :
    topTurns a f * R = Outlier.radius a.M (topFactor a f * R) := by
  have mp : 0 < a.M := by have := big_M a.S;omega
  have hm := topMoment_pos hf reg
  have rt_mp := rt_pos mp
  have cp : (col:ℝ) ≠ 0 := by exact_mod_cast col_pos.ne'
  unfold topTurns topTau topFactor Outlier.radius N
  field_simp
  ring

theorem topTurns_bounds (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f) :
    0 < topTurns a f ∧ 1/(rt a.M)^3 ≤ topTurns a f ∧ topTurns a f ≤ 512/(rt a.M) := by
  have mp : 1024 ≤ (rt a.M) := by
    exact_mod_cast rt_le (show 1024 ≤ a.M by have := big_M a.S; omega)
  have m1 : 1 ≤ (rt a.M) := by linarith only [mp]
  have m0 : 0 < (rt a.M) := by linarith only [mp]
  have np : 1 ≤ (N a:ℝ) := by
    exact_mod_cast (show 0 < N a by unfold N Saddle.startBlock; positivity)
  have m2 : √(rt a.M) ≤ (rt a.M) := by
    apply le_of_sq_le_sq _ m0.le
    rw [sq_sqrt m0.le]
    exact le_self_pow₀ m1 (by decide)
  have sn : (col:ℝ)*N a ≤ √(rt a.M) := by
    have big := Saddle.large a.h a.S
    have cT := Saddle.col_T a.S
    have c1 := col_one
    have tp : 0 < Saddle.T a.M := by linarith only [cT,c1]
    have b : (N a:ℝ) ≤ √(rt a.M) / Saddle.T a.M^5 := by
      simpa only [N,Saddle.startBlock,Nat.cast_pow,Nat.cast_ofNat] using (first_bounds a.h a.S).1
    rw [le_div_iff₀ (by positivity)] at b
    refine le_trans ?_ b
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have t1 : 1 ≤ Saddle.T a.M := by linarith only [cT,c1]
    exact (by linarith only [cT,c1] : (col:ℝ) ≤ Saddle.T a.M).trans
      (le_self_pow₀ t1 (by decide))
  obtain ⟨hl,hu⟩ := topFactor_bounds hf reg
  have l : 1/1024 ≤ topFactor a f * (col * N a) := hl.trans
    (le_mul_of_one_le_right ((by norm_num : (0:ℝ) ≤ 1/1024).trans hl)
      (one_le_mul_of_one_le_of_one_le col_one np))
  have u : topFactor a f * (col * N a) ≤ 512 * √(rt a.M) :=
    mul_le_mul hu sn (by positivity) (by norm_num)
  have e := topTurns_radius hf reg 1
  rw [mul_one,mul_one,Outlier.radius] at e
  change topTurns a f = col * topFactor a f * (N a:ℝ) / ((rt a.M)*√(rt a.M)) at e
  rw [mul_comm (col:ℝ),mul_assoc] at e
  rw [e]
  have c1 := col_one
  have low : 1/(rt a.M)^3 ≤ topFactor a f * (col * N a) / ((rt a.M)*√(rt a.M)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left m2 m0.le,
      mul_le_mul_of_nonneg_right mp (sq_nonneg (rt a.M)),
      mul_le_mul_of_nonneg_right l (pow_nonneg m0.le 3)]
  refine ⟨lt_of_lt_of_le (by positivity) low,low,?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right u m0.le]

theorem topTurns_small {R : ℝ} (hR : 0 < R) :
    ∃ m : ℕ, ∀ (a : Sample) (f : ℕ → ℕ), m ≤ a.M → Profile a.n f →
      Sweep.Regular (index a.u) a.M f → topTurns a f * R ≤ 1/2000 := by
  obtain ⟨m,hm⟩ := exists_nat_gt (2000*512*R)
  refine ⟨m,?_⟩
  intro a f h hf reg
  have tr := (topTurns_bounds hf reg).2.2
  have mp : 0 < a.M := by have := big_M a.S;omega
  have rt_mp := rt_pos mp
  have x : 2000*512*R ≤ (rt a.M) := hm.le.trans (rt_le h)
  refine (mul_le_mul_of_nonneg_right tr hR.le).trans ?_
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [x]

theorem topTurns_cutoff {R : ℝ} (hR : 0 < R) :
    ∃ m : ℕ, ∀ (a : Sample) (f : ℕ → ℕ), m ≤ a.M → Profile a.n f →
      Sweep.Regular (index a.u) a.M f →
      Outlier.Small (index a.u) (topTurns a f * R) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (exp (512*R))
  refine ⟨m,?_⟩
  intro a f h hf reg
  have mp : 0 < (rt a.M) := rt_pos (by have := big_M a.S;omega)
  have x : 512*R ≤ Saddle.T a.M := (Real.le_log_iff_exp_le mp).mpr
    (hm.le.trans (rt_le h))
  obtain ⟨hl,hu⟩ := topFactor_bounds hf reg
  have hp : 0 < topFactor a f := lt_of_lt_of_le (by norm_num) hl
  rw [topTurns_radius hf reg]
  exact Outlier.top_small a.h a.S (mul_pos hp hR)
    ((mul_le_mul_of_nonneg_right hu hR.le).trans x)


end Contour.Torus.Iterated.Fitted.Outside

