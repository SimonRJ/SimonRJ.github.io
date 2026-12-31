import Hopkins.GaussianPair
import Hopkins.CurveCost

/-!
# Signed multiplier of the balanced two-cluster saddle contribution

The packet studied here omits the positive real exponential, rank powers,
factorials and Gaussian constants. The theorem proves a strictly negative
limit for the remaining explicit algebraic and analytic multiplier. It
does not assert that the integral is asymptotic to this contribution.
-/
noncomputable section
namespace Hopkins
open Filter Topology
open scoped ComplexConjugate

/-- Complex Hessian and strict descent in the oriented local coordinate. -/
theorem peak_tangent_descent {c : ℝ → ℂ} {g : ℂ → ℂ} {q t : ℝ}
    (hg : AnalyticAt ℂ g (c t)) (hc : c t ≠ 0) (hp : PeakAt c g q t) :
    0 < (saddleBeta g q (c t) * unitTangent c t ^ 2).re := by
  have hd : deriv g (c t) = (q:ℂ) / c t :=
    (eq_div_iff hc).mpr ((mul_comm _ _).trans hp.2.2.1)
  have hh := hp.2.2.2
  rw [cost_second_eq hg hp.1 hc, hd, sub_self, zero_mul, add_zero] at hh
  have he : saddleBeta g q (c t) * rawTangent c t ^ 2 =
      -((deriv (deriv g) (c t) * deriv c t + (q:ℂ) * deriv c t / (c t)^2) * deriv c t) := by
    rw [saddleBeta, iteratedDeriv_succ, iteratedDeriv_one, rawTangent, div_pow, mul_pow,
      Complex.I_sq]
    field_simp
    ring
  rw [unitTangent, div_pow, ← mul_div_assoc, he, ← Complex.ofReal_pow,
    Complex.div_ofReal_re, Complex.neg_re]
  exact div_pos (neg_pos.mpr hh)
    (pow_pos (norm_pos_iff.mpr (raw_tangent_ne_zero hp hc)) 2)

theorem PeakWitness.beta_ne {z : ℂ} {g : ℂ → ℂ} {q u : ℝ}
    (h : PeakWitness g q u z) (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) :
    saddleBeta g q z ≠ 0 := by
  have hm := mem_ball_zero_iff.mpr h.data.1
  have hn : z ≠ 0 := by
    have hi := h.data.2.1
    rintro rfl
    simp at hi
  obtain ⟨c,_,_,_,t,_,rfl,_,_,hp,_⟩ := h
  have hd := peak_tangent_descent (hg.analyticAt (Metric.isOpen_ball.mem_nhds hm)) hn hp
  intro he
  simp [he] at hd

/-- Opposite orientations of the path and complex conjugation give
the required partner. No choice of a complex square root is involved. -/
theorem peak_gaussian_identity {g : ℂ → ℂ} {c : ℝ → ℂ} {q t : ℝ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hs : ∀ z ∈ Metric.ball (0 : ℂ) 1, g (conj z) = conj (g z))
    (hc : OneTurn c) (hsym : ∀ s ∈ Set.Icc (0:ℝ) 1, c (1-s) = conj (c s))
    (ht : t ∈ Set.Ioo (0:ℝ) 1) (hp : PeakAt c g q t) (hp' : PeakAt c g q (1-t))
    (m : ℕ) :
    gaussianTangent m (unitTangent c t) (saddleBeta g q (c t)) *
      gaussianTangent m (unitTangent c (1-t)) (saddleBeta g q (c (1-t))) =
        ((‖saddleBeta g q (c t)‖⁻¹ ^ (m^2) : ℝ) : ℂ) := by
  have ht' : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
  have hn := norm_pos_iff.mp (hc.disk t ht').1
  have hm := mem_ball_zero_iff.mpr (hc.disk t ht').2
  have ha := hg.analyticAt (Metric.isOpen_ball.mem_nhds hm)
  rw [unit_tangent_conj hsym ht hp hp', hsym t ht', saddle_beta_conj hg hs hm]
  exact gaussian_pair m (unit_tangent_norm hp hn) (peak_tangent_descent ha hn hp)

/-- Hessian moduli have the powers one and nine for the two cluster sizes. -/
def signedMultiplier (A : ℕ → ℝ) (g : ℂ → ℂ) (p q : ℝ) (L : ℕ) (z w : ℂ) :=
  ((‖saddleBeta g p z‖⁻¹ * ‖saddleBeta g q w‖⁻¹ ^ 9 : ℝ) : ℂ) * saddleTailFactor A L z w

def limitingMultiplier (x : ℕ → ℝ) (q L j : ℕ) (z w : ℂ) :=
  signedMultiplier (limitCouplingCoeff x (1-1/(j:ℝ))) (limitPhase x (1-1/(j:ℝ)))
    (q + 1/(j:ℝ)) q L z w

def columnMultiplier [Palette] (f : ℕ → ℕ) (q L j n : ℕ) (z w : ℂ) :=
  let r := (paperRank q L j n : ℝ)
  let C := ratioLayout paperScale paperCore q L j n
  signedMultiplier (columnCouplingCoeff f r) (columnPhase f r)
    ((C.first:ℝ)/r) ((C.second:ℝ)/r) L z w

variable {x : ℕ → ℝ} {m : ℕ → ℕ} {f : ℕ → ℕ → ℕ}

theorem paper_beta_limit [Palette] (q : ℕ) (hq : 1 ≤ q) (L : ℕ) (hL : 3 ≤ L)
    (j : ℕ) (hj : 2 ≤ j) (hm : StrictMono m)
    (hf : ProfileLimit (stretch OPAC038.Limit.alpha) x m f)
    {z : ℕ → ℂ} {a : ℂ} (hz : Tendsto z atTop (𝓝 a)) (ha : ‖a‖ < 1)
    {p : ℕ → ℝ} {y : ℝ} (hp : Tendsto p atTop (𝓝 y)) :
    Tendsto (fun i => saddleBeta (columnPhase (f i) (paperRank q L j (m i))) (p i) (z i))
      atTop (𝓝 (saddleBeta (limitPhase x (1-1/(j:ℝ))) y a)) := by
  have hj' : (1:ℝ) < j := Nat.one_lt_cast.mpr hj
  have hγ := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hj')).mpr hj')
  have hd := phase_deriv_at_limit (r := fun i => (paperRank q L j (m i) : ℝ)) hf hγ
    ((paper_layout_scale q hq L hL j hj).comp hm.tendsto_atTop) 2 hz ha
  exact ((hz.pow 2).mul hd).add ((Complex.continuous_ofReal.tendsto y).comp hp)

theorem paper_multiplier_limit [Palette] (q : ℕ) (hq : 1 ≤ q) (L : ℕ) (hL : 3 ≤ L)
    (j : ℕ) (hj : 2 ≤ j) (hm : StrictMono m)
    (hf : ProfileLimit (stretch OPAC038.Limit.alpha) x m f)
    {u v : ℝ} (h : PairAt x q j u v) {z w : ℕ → ℂ} {a b : ℂ}
    (ha : PeakWitness (limitPhase x (1-1/(j:ℝ))) (q + 1/(j:ℝ)) u a)
    (hb : PeakWitness (limitPhase x (1-1/(j:ℝ))) q v b)
    (hz : Tendsto z atTop (𝓝 a)) (hw : Tendsto w atTop (𝓝 b)) :
    Tendsto (fun i => columnMultiplier (f i) q L j (m i) (z i) (w i))
      atTop (𝓝 (limitingMultiplier x q L j a b)) := by
  obtain ⟨hr,hr'⟩ := paper_layout_ratios q hq L hL j hj
  have hu := paper_beta_limit q hq L hL j hj hm hf hz ha.data.1 (hr.comp hm.tendsto_atTop)
  have hv := paper_beta_limit q hq L hL j hj hm hf hw hb.data.1 (hr'.comp hm.tendsto_atTop)
  have ht := saddle_tail_limit q hq L hL j hj hm hf hz hw ha.data.1 hb.data.1
    ha.data.2.1 hb.data.2.1
  have hu' := hu.norm.inv₀ (norm_ne_zero_iff.mpr (ha.beta_ne h.1.1))
  have hv' := hv.norm.inv₀ (norm_ne_zero_iff.mpr (hb.beta_ne h.2.1))
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp (hu'.mul (hv'.pow 9))).mul ht

/-- This theorem covers the balanced multiplier, not the integral itself.
The degrees and nodes in the last conclusion are allowed to vary. -/
theorem pairAt_signed_multiplier [Palette] {q j L : ℕ} (hq : 1 ≤ q) (hL : 3 ≤ L) (hj : 2 ≤ j)
    {u v : ℝ} (h : PairAt x q j u v) (hs : chebU u (L-1) * chebCube v (L-3) ≠ 0) :
    ∃ a b : ℂ, PeakWitness (limitPhase x (1 - 1/(j:ℝ))) (q + 1/(j:ℝ)) u a ∧
      PeakWitness (limitPhase x (1 - 1/(j:ℝ))) q v b ∧ a ≠ b ∧
      ∃ c : ℝ, 0 < c * (chebU u (L-1) * chebCube v (L-3)) ∧ limitingMultiplier x q L j a b = (c : ℂ) ∧
      ∀ {m : ℕ → ℕ} {f : ℕ → ℕ → ℕ}, StrictMono m →
        ProfileLimit (stretch OPAC038.Limit.alpha) x m f →
        ∀ {z w : ℕ → ℂ}, Tendsto z atTop (𝓝 a) → Tendsto w atTop (𝓝 b) →
        Tendsto (fun i => columnMultiplier (f i) q L j (m i) (z i) (w i)) atTop (𝓝 (c : ℂ)) := by
  obtain ⟨a,b,ha,hb,hne,c,hc,he⟩ := pairAt_tail_sign hj h hs
  let g := limitPhase x (1-1/(j:ℝ))
  let d := ‖saddleBeta g (q+1/(j:ℝ)) a‖⁻¹ * ‖saddleBeta g q b‖⁻¹ ^ 9
  have hd : 0 < d :=
    mul_pos (inv_pos.mpr (norm_pos_iff.mpr (ha.beta_ne h.1.1)))
      (pow_pos (inv_pos.mpr (norm_pos_iff.mpr (hb.beta_ne h.2.1))) 9)
  have hval : limitingMultiplier x q L j a b = ((d*c : ℝ) : ℂ) := by
    rw [limitingMultiplier, signedMultiplier, he, Complex.ofReal_mul d c]
  refine ⟨a,b,ha,hb,hne,d*c,by rw [mul_assoc]; exact mul_pos hd hc,hval,?_⟩
  intro m f hm hf z w hz hw
  rw [← hval]
  exact paper_multiplier_limit q hq L hL j hj hm hf h ha hb hz hw

end Hopkins
