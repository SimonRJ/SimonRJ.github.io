import Hopkins.InverseBase
import Hopkins.SimpleAt
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# The inverse branch forces every radial segment to cross the level

A branch of F⁻¹ taking values in a strictly smaller disk cannot have
a ray from the origin out past that disk along which ‖F‖ stays below
the branch radius. The identity theorem would give ψ ∘ F = id there.
This proves the ray estimate without constructing a contour.
-/
namespace Hopkins
open Filter Topology Set Metric

variable {F ψ g : ℂ → ℂ} {R r : ℝ} {z w : ℂ} {q : ℕ}

theorem inverseMap_zero (g : ℂ → ℂ) (q : ℕ) : inverseMap g q 0 = 0 := by
  simp [inverseMap]

theorem inverseMap_eq_zero_iff (g : ℂ → ℂ) (q : ℕ) (z : ℂ) :
    inverseMap g q z = 0 ↔ z = 0 := by
  simp [inverseMap,Complex.exp_ne_zero]

theorem norm_inverseMap (g : ℂ → ℂ) (q : ℕ) (z : ℂ) :
    ‖inverseMap g q z‖ = ‖z‖ * Real.exp (-((g z).re / (q:ℝ))) := by
  rw [inverseMap, norm_mul, Complex.norm_exp, Complex.neg_re,
    ← Complex.ofReal_natCast, Complex.div_ofReal_re]

theorem cost_inverseMap (g : ℂ → ℂ) (hq : 0 < q) (hn : z ≠ 0) :
    cost g q z = -(q : ℝ) * Real.log ‖inverseMap g q z‖ := by
  rw [cost, norm_inverseMap, Real.log_mul (norm_ne_zero_iff.mpr hn) (Real.exp_pos _).ne',
    Real.log_exp]
  have hq' : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  field_simp
  ring

theorem inverseMap_deriv_zero_iff (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hq : 0 < q) (hz : z ∈ ball (0:ℂ) 1) :
    deriv (inverseMap g q) z = 0 ↔ z * deriv g z = (q:ℂ) := by
  rw [inverseMap_deriv hg q hz,mul_eq_zero,or_iff_right (Complex.exp_ne_zero _),
    sub_eq_zero,eq_comm,div_eq_one_iff_eq (Nat.cast_ne_zero.mpr hq.ne')]

/-- A simple critical root of the phase gives a quadratic critical point of F. -/
theorem inverseMap_second_ne (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hq : 0 < q) (hz : z ∈ ball (0:ℂ) 1) (h : SimpleAt g q z) :
    deriv (deriv (inverseMap g q)) z ≠ 0 := by
  have hq' : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have e : deriv (inverseMap g q) =ᶠ[𝓝 z]
      fun u => Complex.exp (-(g u/(q:ℂ))) * (1 - u * deriv g u / q) :=
    (show ∀ᶠ u in 𝓝 z, u ∈ ball (0:ℂ) 1 from isOpen_ball.mem_nhds hz).mono
      (fun _ hu => inverseMap_deriv hg q hu)
  have hd := (((hg z hz).differentiableAt.hasDerivAt.div_const (q:ℂ)).neg.cexp)
  have ht : DifferentiableAt ℂ (fun u => u * deriv g u) z :=
    differentiableAt_id.mul (hg.deriv z hz).differentiableAt
  have hh := hd.mul ((ht.hasDerivAt.div_const (q:ℂ)).const_sub 1)
  rw [e.deriv_eq, hh.deriv,h.1,div_self hq',sub_self,mul_zero,zero_add]
  exact mul_ne_zero (Complex.exp_ne_zero _) (neg_ne_zero.mpr (div_ne_zero h.2 hq'))

/-- The identity theorem propagates the inverse identity throughout any
connected set containing zero on which the composition is analytic. -/
theorem DiskBranch.left_inverse_on (hp : DiskBranch F ψ R) (hf : F 0 = 0)
    (hu : ψ 0 = 0) {S : Set ℂ} (hs : IsPreconnected S) (h0 : (0:ℂ) ∈ S)
    (hF : AnalyticOnNhd ℂ F S) (hm : MapsTo F S (ball 0 R)) :
    EqOn (ψ ∘ F) (fun u => u) S := by
  have hψ := hp.2.1.analyticOnNhd isOpen_ball
  have han : AnalyticOnNhd ℂ (ψ ∘ F) S := fun u h => (hψ _ (hm h)).comp (hF _ h)
  apply han.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_id hs h0
  have hnear : ∀ᶠ u in 𝓝[≠] (0:ℂ), u ∈ ball 0 R :=
    nhdsWithin_le_nhds (ball_mem_nhds _ hp.1)
  have hlim : Tendsto ψ (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have ht := (hψ 0 (mem_ball_self hp.1)).continuousAt.tendsto
      rw [hu] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    · filter_upwards [hnear,self_mem_nhdsWithin] with u h hu'
      intro ha
      have h' := hp.2.2.2 u h
      rw [show ψ u = 0 from ha,hf] at h'
      exact hu' h'.symm
  apply hlim.frequently
  apply Eventually.frequently
  filter_upwards [hnear] with u hu'
  exact congrArg ψ (hp.2.2.2 u hu')

theorem DiskBranch.ray_crosses (hp : DiskBranch (inverseMap g q) ψ R)
    (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hr : r < 1) (hb : ∀ y ∈ ball (0:ℂ) R, ‖ψ y‖ ≤ r) (hw : ‖w‖ = 1) :
    ∃ a ∈ Ioo (0:ℝ) 1, R ≤ ‖inverseMap g q ((a:ℂ) * w)‖ := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hb 0 (mem_ball_self hp.1))
  obtain ⟨s,hrs,hs⟩ := exists_between hr
  have hs0 := hr0.trans hrs.le
  let f (a : ℝ) := (a:ℂ) * w
  let S := f '' Icc 0 s
  have hnorm (a : ℝ) (ha : 0 ≤ a) : ‖f a‖ = a := by
    rw [show f a = (a:ℂ)*w from rfl, norm_mul, hw, mul_one, Complex.norm_real,
      Real.norm_of_nonneg ha]
  have h0 : (0:ℂ) ∈ S := ⟨0,⟨le_rfl,hs0⟩,by simp [f]⟩
  have hcon : IsPreconnected S :=
    isPreconnected_Icc.image f (Complex.continuous_ofReal.mul continuous_const).continuousOn
  have hsub : S ⊆ ball (0:ℂ) 1 := by
    rintro _ ⟨a,ha,rfl⟩
    rw [mem_ball_zero_iff, hnorm a ha.1]
    exact ha.2.trans_lt hs
  have hu : ψ 0 = 0 := (inverseMap_eq_zero_iff g q _).mp (hp.2.2.2 0 (mem_ball_self hp.1))
  by_contra! hn
  have hm : MapsTo (inverseMap g q) S (ball 0 R) := by
    rintro _ ⟨a,ha,rfl⟩
    rw [mem_ball_zero_iff]
    rcases ha.1.eq_or_lt with h|h
    · subst a
      simpa [f,inverseMap] using hp.1
    · exact hn a ⟨h,ha.2.trans_lt hs⟩
  have he := hp.left_inverse_on (inverseMap_zero g q) hu hcon h0
    ((inverseMap_analytic hg q).mono hsub) hm
  have hfs : f s ∈ S := ⟨s,⟨hs0,le_rfl⟩,rfl⟩
  have hle := hb _ (hm hfs)
  rw [show ψ (inverseMap g q (f s)) = f s from he hfs, hnorm s hs0] at hle
  exact not_le.mpr hrs hle

theorem DiskBranch.ray_height {H : ℂ → ℝ} (hp : DiskBranch (inverseMap g q) ψ R)
    (hg : AnalyticOnNhd ℂ g (ball 0 1)) (hq : 0 < q) (hr : r < 1)
    (hb : ∀ y ∈ ball (0:ℂ) R, ‖ψ y‖ ≤ r)
    (hH : ∀ u, ‖u‖ < 1 → H u = (g u).re)
    (hw : ‖w‖ = 1) (hz : ‖z‖ < 1) (he : ‖inverseMap g q z‖ = R) :
    ∃ a ∈ Ioc (0:ℝ) 1, saddleHeight H q ((a:ℂ)*w) ≤ saddleHeight H q z := by
  obtain ⟨a,ha,hcross⟩ := hp.ray_crosses hg hr hb hw
  have hnorm : ‖(a:ℂ) * w‖ = a := by
    rw [norm_mul, hw, mul_one, Complex.norm_real, Real.norm_of_nonneg ha.1.le]
  have hne : (a:ℂ) * w ≠ 0 := norm_pos_iff.mp (hnorm.symm ▸ ha.1 : 0 < ‖(a:ℂ) * w‖)
  have hzn : z ≠ 0 := by
    intro h
    rw [h,inverseMap_zero,norm_zero] at he
    exact hp.1.ne he
  refine ⟨a,⟨ha.1,ha.2.le⟩,?_⟩
  rw [saddleHeight,saddleHeight,hH _ (hnorm.trans_lt ha.2),hH _ hz]
  change cost g q _ ≤ cost g q _
  rw [cost_inverseMap g hq hne, cost_inverseMap g hq hzn,he]
  exact mul_le_mul_of_nonpos_left (Real.log_le_log hp.1 hcross) (neg_nonpos.mpr (Nat.cast_nonneg _))

end Hopkins
