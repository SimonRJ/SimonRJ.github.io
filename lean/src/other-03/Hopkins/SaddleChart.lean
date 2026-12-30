import Hopkins.InverseRay
import Hopkins.MorseChart
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Descent at simple critical points in inverse coordinates

In the chart F(U(t)) = F(z) exp(-t²), moving horizontally toward
the imaginary axis never increases the height. The imaginary axis
itself parametrises a regular descent arc with curvature exactly -2q.
-/

noncomputable section
namespace Hopkins
open Filter Topology Set Metric

/-- The point on the horizontal segment from the imaginary axis to p. -/
def horizontalPoint (p : ℂ) (s : ℝ) : ℂ := ⟨s*p.re,p.im⟩

theorem horizontal_bounds (p : ℂ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    ‖horizontalPoint p s‖ ≤ ‖p‖ ∧ (horizontalPoint p s ^ 2).re ≤ (p^2).re := by
  have hm : (s*p.re)^2 ≤ p.re^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hs.1 hs.2)
  rw [sq] at hm
  rw [sq] at hm
  constructor
  · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
    exact add_le_add_right hm _
  · rw [sq,sq,Complex.mul_re,Complex.mul_re]
    exact sub_le_sub_right hm _

theorem horizontal_endpoints (p : ℂ) :
    horizontalPoint p 0 = (p.im:ℂ) * Complex.I ∧ horizontalPoint p 1 = p := by
  constructor <;> apply Complex.ext <;> simp [horizontalPoint]

def saddleArc (U : ℂ → ℂ) (y : ℝ) := U ((y:ℂ) * Complex.I)

private theorem saddle_arc_regular {U : ℂ → ℂ} (ha : AnalyticAt ℂ U 0)
    (hn : deriv U 0 ≠ 0) :
    ContDiffAt ℝ 2 (saddleArc U) 0 ∧ deriv (saddleArc U) 0 ≠ 0 := by
  let c := fun y : ℝ => (y:ℂ) * Complex.I
  have hc : AnalyticAt ℝ c 0 := (Complex.ofRealCLM.analyticAt 0).mul
    (analyticAt_const (v := Complex.I))
  have h0 : c 0 = 0 := by simp [c]
  have hu : AnalyticAt ℂ U (c 0) := h0.symm ▸ ha
  have hd : HasDerivAt c Complex.I 0 := by
    simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul] using
      ((Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).mul_const Complex.I)
  constructor
  · exact (hu.restrictScalars.comp (f := c) hc).contDiffAt
  · change deriv (U ∘ c) 0 ≠ 0
    rw [(ha.differentiableAt.hasDerivAt.comp_of_eq 0 hd h0.symm).deriv]
    exact mul_ne_zero hn Complex.I_ne_zero

private theorem second_parabola {A q : ℝ} {f : ℝ → ℝ}
    (he : ∀ᶠ y in 𝓝 (0:ℝ), f y = A - q*y^2) :
    deriv (deriv f) 0 = -(2*q) := by
  have hv : f =ᶠ[𝓝 (0:ℝ)] fun y => A - q*y^2 := he
  have hd : deriv (fun y : ℝ => A - q*y^2) = fun y => -(2*q)*y := by
    funext y
    rw [deriv_const_sub,deriv_const_mul_field,deriv_pow]
    norm_num
    ring
  rw [hv.deriv.deriv_eq,hd,deriv_const_mul_field,deriv_id'',mul_one]

/-- A single inverse chart with a full neighborhood of validity,
including both kinds of path segments through a critical window. -/
structure SaddleData (g : ℂ → ℂ) (q : ℕ) (z : ℂ) (v U : ℂ → ℂ) (δ : ℝ) : Prop where
  radius : 0 < δ
  coordinate : AnalyticAt ℂ v z
  centre : v z = 0
  regular : deriv v z ≠ 0
  expression : ∀ᶠ u in 𝓝 z, inverseMap g q u = inverseMap g q z * Complex.exp (-(v u ^ 2))
  analytic : AnalyticAt ℂ U 0
  origin : U 0 = z
  tangent : deriv U 0 ≠ 0
  left_inv : ∀ᶠ u in 𝓝 z, U (v u) = u
  right_inv : ∀ t ∈ ball (0:ℂ) δ, v (U t) = t
  image : ∀ t ∈ ball (0:ℂ) δ, AnalyticAt ℂ U t ∧ U t ≠ 0 ∧ ‖U t‖ < 1
  normal : ∀ t ∈ ball (0:ℂ) δ, inverseMap g q (U t) =
    inverseMap g q z * Complex.exp (-(t^2))
  height : ∀ t ∈ ball (0:ℂ) δ, cost g q (U t) = cost g q z + (q:ℝ) * (t^2).re
  horizontal : ∀ p ∈ ball (0:ℂ) δ, ∀ s ∈ Icc (0:ℝ) 1,
    horizontalPoint p s ∈ ball (0:ℂ) δ ∧ cost g q (U (horizontalPoint p s)) ≤ cost g q (U p)
  vertical : ∀ y : ℝ, |y| < δ → cost g q (saddleArc U y) = cost g q z - (q:ℝ)*y^2
  peak : PeakAt (saddleArc U) g q 0
  curvature : deriv (deriv (fun y => cost g q (saddleArc U y))) 0 = -(2*(q:ℝ))

def SaddleChart (g : ℂ → ℂ) (q : ℕ) (z : ℂ) : Prop :=
  ∃ (v U : ℂ → ℂ) (δ : ℝ), SaddleData g q z v U δ

theorem saddle_chart {g : ℂ → ℂ} {q : ℕ} {z : ℂ}
    (hg : AnalyticOnNhd ℂ g (ball 0 1)) (hq : 0 < q)
    (hz : z ∈ ball (0:ℂ) 1) (hs : SimpleAt g q z) : SaddleChart g q z := by
  have hz' : z ≠ 0 := by
    intro h
    have hne : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    exact hne (hs.1.symm.trans (by rw [h,zero_mul]))
  have hn : inverseMap g q z ≠ 0 := (inverseMap_eq_zero_iff g q z).not.mpr hz'
  obtain ⟨v,U,hv,h0,hv',he,ha,hu,ht,hl,hr,hF⟩ := morse_chart
    (inverseMap_analytic hg q z hz) hn ((inverseMap_deriv_zero_iff hg hq hz).mpr hs.1)
    (inverseMap_second_ne hg hq hz hs)
  have hm := ha.continuousAt.tendsto
  rw [hu] at hm
  have hi : ∀ᶠ t in 𝓝 (0:ℂ), AnalyticAt ℂ U t ∧ U t ≠ 0 ∧ ‖U t‖ < 1 := by
    filter_upwards [ha.eventually_analyticAt,hm.eventually_ne hz',
      hm.norm.eventually_lt_const (mem_ball_zero_iff.mp hz)] with t ht₁ ht₂ ht₃
    exact ⟨ht₁,ht₂,ht₃⟩
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp (hi.and (hr.and hF))
  have height (t : ℂ) (ht : t ∈ ball (0:ℂ) δ) :
      cost g q (U t) = cost g q z + (q:ℝ) * (t^2).re := by
    rw [cost_inverseMap g hq (h ht).1.2.1,cost_inverseMap g hq hz',(h ht).2.2,
      norm_mul,Complex.norm_exp,Complex.neg_re,Real.log_mul (norm_ne_zero_iff.mpr hn)
        (Real.exp_pos _).ne',Real.log_exp]
    ring
  have vertical (y : ℝ) (hy : |y| < δ) :
      cost g q (saddleArc U y) = cost g q z - (q:ℝ)*y^2 := by
    have hy' : (y:ℂ) * Complex.I ∈ ball (0:ℂ) δ := by
      rwa [mem_ball_zero_iff,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    rw [saddleArc,height _ hy',mul_pow,Complex.I_sq,mul_neg_one,Complex.neg_re,
      ← Complex.ofReal_pow,Complex.ofReal_re,mul_neg,← sub_eq_add_neg]
  have hvv : ∀ᶠ y in 𝓝 (0:ℝ), cost g q (saddleArc U y) = cost g q z - (q:ℝ)*y^2 := by
    filter_upwards [ball_mem_nhds (0:ℝ) hδ] with y hy
    exact vertical _ (by rwa [mem_ball_zero_iff,Real.norm_eq_abs] at hy)
  have hsecond := second_parabola hvv
  refine ⟨v,U,δ,hδ,hv,h0,hv',he,ha,hu,ht,hl,fun _ h' => (h h').2.1,
    fun _ h' => (h h').1,fun _ h' => (h h').2.2,height,?_,vertical,?_,hsecond⟩
  · intro p hp s hs'
    obtain ⟨hb,hb'⟩ := horizontal_bounds p hs'
    have ht' := mem_ball_zero_iff.mpr (hb.trans_lt (mem_ball_zero_iff.mp hp))
    refine ⟨ht',?_⟩
    rw [height _ ht',height _ hp]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg _)) _
  · obtain ⟨hc,hd⟩ := saddle_arc_regular ha ht
    refine ⟨hc,hd,?_,?_⟩
    · simpa only [saddleArc,Complex.ofReal_zero,zero_mul,hu] using hs.1
    · rw [hsecond]
      exact neg_neg_of_pos (by positivity)

/-- A connector that starts at a lifted endpoint of the enlarged contour
lies entirely below its level, with the full outward radial penalty. -/
theorem SaddleData.connector {g : ℂ → ℂ} {q : ℕ} {z : ℂ} {v U : ℂ → ℂ} {δ : ℝ}
    (h : SaddleData g q z v U δ) {p : ℂ} (hp : p ∈ ball (0:ℂ) δ)
    {ξ : ℝ} (he : (p^2).re = -ξ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    cost g q (U (horizontalPoint p s)) ≤ cost g q z - (q:ℝ) * ξ := by
  have hc := (h.horizontal p hp s hs).2
  rwa [h.height _ hp,he,mul_neg,← sub_eq_add_neg] at hc

end Hopkins
