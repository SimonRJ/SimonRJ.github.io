import Hopkins.TCSaddleLog
import Hopkins.TailSchurIdeal
import Hopkins.TailSchurPeak

/-! # The oscillatory local factor after removing the exact centre value -/
noncomputable section
namespace Hopkins
open Filter Metric Topology Set
open scoped ComplexConjugate

def tcBase (k : ℕ) (G : ℂ → ℂ) (r : ℝ) (z : ℂ) : ℂ :=
  (z^k)⁻¹ * Complex.exp ((r:ℂ)*G z)

def tcRatio (k : ℕ) (G : ℂ → ℂ) (r : ℝ) (z : ℂ) (w : ℂˣ) : ℂ :=
  clusterTerm k G r w / tcBase k G r z

def tcGaussian (β α : ℂ) (x : ℝ) :=
  Complex.exp (-(β * α^2) * (x:ℂ)^2 / 2)

theorem tcBase_exp (k : ℕ) (G : ℂ → ℂ) {r : ℝ} (hr : r ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    tcBase k G r z = Complex.exp ((r:ℂ) * tcLogPhase G ((k:ℝ)/r) z) := by
  have he : (r:ℂ) * tcLogPhase G ((k:ℝ)/r) z =
      -((k:ℂ)*Complex.log z) + (r:ℂ)*G z := by
    rw [tcLogPhase,Complex.ofReal_div,Complex.ofReal_natCast]
    field_simp [Complex.ofReal_ne_zero.mpr hr]
    ring
  rw [he,Complex.exp_add,Complex.exp_neg,Complex.exp_nat_mul,Complex.exp_log hz,tcBase]

theorem tcRatio_eq (k : ℕ) (G : ℂ → ℂ) {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0)
    (w : ℂˣ) :
    tcRatio k G r z w = Complex.exp ((Real.sqrt r:ℂ)^2 *
      (tcLogPhase G ((k:ℝ)/r) w - tcLogPhase G ((k:ℝ)/r) z)) := by
  rw [tcRatio,show clusterTerm k G r w = tcBase k G r (w:ℂ) by rfl,
    tcBase_exp _ _ hr.ne' w.ne_zero,tcBase_exp _ _ hr.ne' hz,
    ← Complex.ofReal_pow,Real.sq_sqrt hr.le,mul_sub,Complex.exp_sub]

theorem tc_ratio_limit {g : ℂ → ℂ} {G : ℕ → ℂ → ℂ} {q : ℝ}
    {k : ℕ → ℕ} {r : ℕ → ℝ} {a α : ℂ} {z : ℕ → ℂ} {w : ℕ → ℂˣ}
    (ha : a.im ≠ 0) (ha' : ‖a‖ < 1)
    (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hG : ∀ᶠ i in atTop, AnalyticOnNhd ℂ (G i) (ball 0 1))
    (hl : TendstoLocallyUniformlyOn G g atTop (ball 0 1))
    (hr : Tendsto r atTop atTop) (hQ : Tendsto (fun i => (k i:ℝ)/r i) atTop (𝓝 q))
    (hz : Tendsto z atTop (𝓝 a)) (hw : Tendsto (fun i => (w i:ℂ)) atTop (𝓝 a))
    (hzero : ∀ᶠ i in atTop, z i * deriv (G i) (z i) = ((k i:ℝ)/r i:ℝ))
    (x : ℝ) (hscale : Tendsto (fun i => (Real.sqrt (r i):ℂ) * ((w i:ℂ)-z i))
      atTop (𝓝 (Complex.I * a * α * (x:ℂ)))) :
    Tendsto (fun i => tcRatio (k i) (G i) (r i) (z i) (w i)) atTop
      (𝓝 (tcGaussian (saddleBeta g q a) α x)) := by
  have hne : a ≠ 0 := by intro e; apply ha; rw [e]; rfl
  have h := tc_saddle_log (s := fun i => (Real.sqrt (r i):ℂ)) ha ha' hg hG hl
    hQ hz hw hscale hzero
  rw [tc_saddle_exponent hne] at h
  apply (Complex.continuous_exp.continuousAt.tendsto.comp h).congr'
  filter_upwards [hr.eventually (eventually_gt_atTop 0),hz.eventually_ne hne] with i hi hi'
  exact (tcRatio_eq _ _ hi hi' _).symm

theorem tcBase_pair (k : ℕ) {G : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    {z : ℂ} (hz : z ≠ 0) (hconj : G (conj z) = conj (G z)) :
    tcBase k G r z * tcBase k G r (conj z) =
        (Real.exp (2*r*cost G ((k:ℝ)/r) z):ℂ) := by
  have hc : tcBase k G r (conj z) = conj (tcBase k G r z) := by
    simp only [tcBase,hconj,map_mul,map_inv₀,map_pow,Complex.conj_ofReal,← Complex.exp_conj]
  have hn : ‖tcBase k G r z‖ = Real.exp (r * cost G ((k:ℝ)/r) z) :=
    clusterTerm_norm k G hr (Units.mk0 z hz)
  rw [hc,Complex.mul_conj,Complex.normSq_eq_norm_sq,hn,mul_assoc,two_mul,Real.exp_add,pow_two]

theorem tcGaussian_conj (β α : ℂ) (x : ℝ) :
    tcGaussian (conj β) (conj α) x = conj (tcGaussian β α x) := by
  simp [map_ofNat,tcGaussian,← Complex.exp_conj]
end Hopkins
