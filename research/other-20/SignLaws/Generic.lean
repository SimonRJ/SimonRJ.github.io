import SignLaws.Isolated
import Hopkins.SimpleRoots

/-!
# The saddle point moves in general position

Almost surely, at every upper root of `z g'(z) = q` in the disk neither the derivative
`D` of `z g'(z)` nor `z D` is real. The proof resamples the first four coordinates.
-/
noncomputable section
open Filter Topology Set Hopkins MeasureTheory
open scoped ComplexConjugate
namespace SignLaws

/-- The first two derivatives of `z g'(z)`. -/
def dRatio (g : ℂ → ℂ) (z : ℂ) : ℂ := deriv g z + z * deriv (deriv g) z
def ddRatio (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  2 * deriv (deriv g) z + z * deriv (deriv (deriv g)) z

theorem hasDerivAt_ratio {g : ℂ → ℂ} {z : ℂ} (hg : AnalyticAt ℂ g z) :
    HasDerivAt (fun w => w * deriv g w) (dRatio g z) z := by
  have := (hasDerivAt_id' z).mul hg.deriv.differentiableAt.hasDerivAt
  simpa [dRatio] using this

theorem hasDerivAt_dRatio {g : ℂ → ℂ} {z : ℂ} (hg : AnalyticAt ℂ g z) :
    HasDerivAt (dRatio g) (ddRatio g z) z := by
  have := hg.deriv.differentiableAt.hasDerivAt.add
    ((hasDerivAt_id' z).mul hg.deriv.deriv.differentiableAt.hasDerivAt)
  convert this using 1
  simp [ddRatio]; ring

/-- The upper half of the disk. -/
def upperDisk : Set ℂ := {z | z ∈ Metric.ball (0:ℂ) 1 ∧ 0 < z.im}

theorem isOpen_upperDisk : IsOpen upperDisk :=
  Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)

/-- The derivative of the condition in the direction of coordinate `n+1`. -/
def turn (n m : ℕ) (D E z : ℂ) : ℝ :=
  (z ^ (m+n) * ((((n:ℂ) + 1 - m) * D - z * E) * conj D)).im

def RealEvent (q n m N : ℕ) : Set (ℕ → ℝ) :=
  boundedSamples ∩ {ω | ∃ z ∈ upperDisk,
    z * deriv (limitPhase (exponentialX ω) 1) z = (q : ℂ) ∧
    (z^m * dRatio (limitPhase (exponentialX ω) 1) z).im = 0 ∧
    1/((N:ℝ)+1) ≤ |turn n m (dRatio (limitPhase (exponentialX ω) 1) z)
      (ddRatio (limitPhase (exponentialX ω) 1) z) z|}

private theorem measurable_third {z : ℂ} (hz : ‖z‖ < 1) :
    Measurable (boundedSamples.indicator
      (fun ω => deriv (deriv (deriv (limitPhase (exponentialX ω) 1))) z)) := by
  apply measurable_restricted_deriv (g := fun ω => deriv (deriv (limitPhase (exponentialX ω) 1)))
    (fun _ hw => measurable_phase_second_eval hw) _ hz
  rintro ω ⟨C,hC⟩
  exact (limitPhase_analytic hC _).deriv.deriv

theorem measurableSet_realEvent (q n m N : ℕ) : MeasurableSet (RealEvent q n m N) := by
  let g1 (ω : ℕ → ℝ) (z : ℂ) := boundedSamples.indicator
      (fun u => deriv (limitPhase (exponentialX u) 1) z) ω
  let g2 (ω : ℕ → ℝ) (z : ℂ) := boundedSamples.indicator
      (fun u => deriv (deriv (limitPhase (exponentialX u) 1)) z) ω
  let g3 (ω : ℕ → ℝ) (z : ℂ) := boundedSamples.indicator
      (fun u => deriv (deriv (deriv (limitPhase (exponentialX u) 1))) z) ω
  let D (ω : ℕ → ℝ) (z : ℂ) := g1 ω z + z * g2 ω z
  let E (ω : ℕ → ℝ) (z : ℂ) := 2 * g2 ω z + z * g3 ω z
  let F (ω : ℕ → ℝ) (z : ℂ) := ‖z * g1 ω z - q‖ + |(z^m * D ω z).im| +
    max 0 (1/((N:ℝ)+1) - |turn n m (D ω z) (E ω z) z|)
  have nn (ω : ℕ → ℝ) (z : ℂ) : F ω z = 0 ↔ z * g1 ω z = q ∧ (z^m * D ω z).im = 0 ∧
      1/((N:ℝ)+1) ≤ |turn n m (D ω z) (E ω z) z| := by
    have a := norm_nonneg (z * g1 ω z - q)
    have b := abs_nonneg (z^m * D ω z).im
    have c := le_max_left 0 (1/((N:ℝ)+1) - |turn n m (D ω z) (E ω z) z|)
    have : F ω z = 0 ↔ (‖z * g1 ω z - q‖ = 0 ∧ |(z^m * D ω z).im| = 0) ∧
        max 0 (1/((N:ℝ)+1) - |turn n m (D ω z) (E ω z) z|) = 0 := by
      change _ + _ + _ = 0 ↔ _
      rw [add_eq_zero_iff_of_nonneg (add_nonneg a b) c,add_eq_zero_iff_of_nonneg a b]
    rw [this,norm_eq_zero,abs_eq_zero,sub_eq_zero,max_eq_left_iff,sub_nonpos,and_assoc]
  have hmeas : MeasurableSet {ω | ∃ z ∈ upperDisk, F ω z = 0} := by
    apply measurableSet_parameter_zero (sigmaCompact_open isOpen_upperDisk) F
    · intro ω z _
      exact add_nonneg (add_nonneg (norm_nonneg _) (abs_nonneg _)) (le_max_left _ _)
    · intro ω
      have cont : ContinuousOn (g1 ω) upperDisk ∧ ContinuousOn (g2 ω) upperDisk ∧
          ContinuousOn (g3 ω) upperDisk := by
        by_cases hω : ω ∈ boundedSamples
        · simp only [g1,g2,g3,indicator_of_mem hω]
          obtain ⟨C,hC⟩ := hω
          have hd := (limitPhase_analytic hC 1).deriv
          exact ⟨hd.continuousOn.mono fun _ h => h.1,hd.deriv.continuousOn.mono fun _ h => h.1,
            hd.deriv.deriv.continuousOn.mono fun _ h => h.1⟩
        · simp only [g1,g2,g3,indicator_of_not_mem hω]
          exact ⟨continuousOn_const,continuousOn_const,continuousOn_const⟩
      obtain ⟨c1,c2,c3⟩ := cont
      have cD : ContinuousOn (D ω) upperDisk := c1.add (continuousOn_id.mul c2)
      have cE : ContinuousOn (E ω) upperDisk :=
        (continuousOn_const.mul c2).add (continuousOn_id.mul c3)
      have cT : ContinuousOn (fun z => turn n m (D ω z) (E ω z) z) upperDisk :=
        Complex.continuous_im.comp_continuousOn ((continuousOn_id.pow _).mul
          (((continuousOn_const.mul cD).sub (continuousOn_id.mul cE)).mul
            (Complex.continuous_conj.comp_continuousOn cD)))
      exact ((((continuousOn_id.mul c1).sub continuousOn_const).norm).add
        (Complex.continuous_im.comp_continuousOn ((continuousOn_id.pow _).mul cD)).abs).add
        (continuousOn_const.sup (continuousOn_const.sub cT.abs))
    · intro z hz
      have hz' := mem_ball_zero_iff.mp hz.1
      have m1 : Measurable (fun ω => g1 ω z) := measurable_phase_deriv_eval hz'
      have m2 : Measurable (fun ω => g2 ω z) := measurable_phase_second_eval hz'
      have m3 : Measurable (fun ω => g3 ω z) := measurable_third hz'
      have mD : Measurable (fun ω => D ω z) := m1.add (m2.const_mul _)
      have mE : Measurable (fun ω => E ω z) := (m2.const_mul _).add (m3.const_mul _)
      have mT : Measurable (fun ω => turn n m (D ω z) (E ω z) z) :=
        Complex.measurable_im.comp ((((mD.const_mul _).sub (mE.const_mul _)).mul
          (Complex.continuous_conj.measurable.comp mD)).const_mul _)
      have mA : Measurable (fun ω => |(z^m * D ω z).im|) :=
        continuous_abs.measurable.comp (Complex.measurable_im.comp (mD.const_mul _))
      have mB : Measurable (fun ω => |turn n m (D ω z) (E ω z) z|) :=
        continuous_abs.measurable.comp mT
      exact ((((m1.const_mul _).sub_const _).norm).add mA).add
        (measurable_const.max (mB.const_sub _))
  apply (measurableSet_boundedSamples.inter hmeas).congr
  ext ω
  by_cases hω : ω ∈ boundedSamples
  · simp only [RealEvent,mem_inter_iff,mem_setOf_eq,nn]
    simp only [D,E,g1,g2,g3,indicator_of_mem hω,dRatio,ddRatio]
  · simp [RealEvent,hω]

theorem countable_section (q n m N : ℕ) {ω : ℕ → ℝ} (hω : BoundedX ω) :
    {u : ℝ | u ∈ Ioc (0:ℝ) 1 ∧ Function.update ω (n+1) u ∈ RealEvent q n m N}.Countable := by
  let g := limitPhase (exponentialX ω) 1
  have hg : AnalyticOnNhd ℂ g (Metric.ball 0 1) := hω.analytic
  have hc := countable_shifts (q := (q:ℂ)) n m
    (fun z hz => hasDerivAt_ratio (hg z hz)) (fun z hz => hasDerivAt_dRatio (hg z hz))
  have hk : 0 < n+1 := Nat.succ_pos n
  apply Set.Countable.mono _ (countable_coefficient_preimage
    (hc.image (fun b => b / ((n+1 : ℕ):ℝ))) (exponentialX ω (n+1)) hk)
  rintro u ⟨hu,_,z,hz,h1,h2,h3⟩
  refine ⟨hu,expQuantile u - exponentialX ω (n+1),⟨z,hz.1,?_⟩,rfl⟩
  let b : ℝ := expQuantile u - exponentialX ω (n+1)
  let G := limitPhase (exponentialX (Function.update ω (n+1) u)) 1
  have hG : AnalyticOnNhd ℂ G (Metric.ball 0 1) := (bounded_update_at hω (n+1) u).analytic
  change z * deriv g z + b * z^(n+1) = q ∧ (z^m * (dRatio g z + b * ((n+1) * z^n))).im = 0 ∧
    turn n m (dRatio g z + b * ((n+1) * z^n)) (ddRatio g z + b * ((n+1) * (n * z^(n-1)))) z ≠ 0
  have hn : ((n+1 : ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have e0 : ∀ w ∈ Metric.ball (0:ℂ) 1, w * deriv G w = w * deriv g w + b * w^(n+1) := by
    intro w hw
    have hh := phase_update_germ hω hk u hw
    have d := (hg w hw).differentiableAt.hasDerivAt.add
      ((hasDerivAt_pow (n+1) w).const_mul (((expQuantile u - exponentialX ω (n+1)) /
        ((n+1 : ℕ):ℝ) : ℝ) : ℂ))
    have := hh.deriv_eq.trans d.deriv
    change deriv G w = _ at this
    rw [this,Complex.ofReal_div,Complex.ofReal_natCast]
    change w * (deriv g w + (b:ℂ) / _ * _) = _
    rw [Nat.add_sub_cancel]
    have hn' : (n:ℂ) + 1 ≠ 0 := by exact_mod_cast hn
    push_cast
    have : (b:ℂ) / ((n:ℂ)+1) * (((n:ℂ)+1) * w^n) = b * w^n := by
      rw [← mul_assoc,div_mul_cancel₀ _ hn']
    rw [this]
    ring
  have e1 : ∀ w ∈ Metric.ball (0:ℂ) 1, dRatio G w = dRatio g w + b * ((n+1) * w^n) := by
    intro w hw
    have ev : (fun w => w * deriv G w) =ᶠ[𝓝 w] fun w => w * deriv g w + b * w^(n+1) :=
      eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) e0
    have a := (hasDerivAt_ratio (hG w hw)).congr_of_eventuallyEq ev.symm
    have b' := (hasDerivAt_ratio (hg w hw)).add ((hasDerivAt_pow (n+1) w).const_mul (b:ℂ))
    simpa using a.unique b'
  have e2 : ddRatio G z = ddRatio g z + b * ((n+1) * (n * z^(n-1))) := by
    have ev : dRatio G =ᶠ[𝓝 z] fun w => dRatio g w + b * ((n+1) * w^n) :=
      eventually_of_mem (Metric.isOpen_ball.mem_nhds hz.1) e1
    have a := (hasDerivAt_dRatio (hG z hz.1)).congr_of_eventuallyEq ev.symm
    exact a.unique ((hasDerivAt_dRatio (hg z hz.1)).add
      (((hasDerivAt_pow n z).const_mul ((n:ℂ)+1)).const_mul (b:ℂ)))
  change z * deriv G z = q at h1
  change (z^m * dRatio G z).im = 0 at h2
  change _ ≤ |turn n m (dRatio G z) (ddRatio G z) z| at h3
  rw [e0 z hz.1] at h1
  rw [e1 z hz.1] at h2 h3
  rw [e2] at h3
  refine ⟨h1,h2,?_⟩
  intro h
  rw [h,abs_zero] at h3
  exact absurd h3 (not_le.mpr (by positivity))

/-- Neither `D` nor `z D` is real at an upper saddle point. -/
theorem model_ae_generic :
    ∀ᵐ ω ∂model, ∀ q : ℕ, 0 < q → ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < z.im →
      z * deriv (limitPhase (exponentialX ω) 1) z = (q : ℂ) →
      dRatio (limitPhase (exponentialX ω) 1) z ≠ 0 ∧
      (dRatio (limitPhase (exponentialX ω) 1) z).im ≠ 0 ∧
      (z * dRatio (limitPhase (exponentialX ω) 1) z).im ≠ 0 := by
  have h : ∀ᵐ ω ∂model, ∀ q n m N : ℕ, ω ∉ RealEvent q n m N := by
    simp only [ae_all_iff]
    exact fun q n m N => ae_of_resample_at (n+1) (measurableSet_realEvent q n m N)
      (ae_boundedX.mono fun _ hω => countable_section q n m N hω)
  filter_upwards [h,ae_boundedX,model_ae_simple] with ω hn hω hs q hq z hz hi he
  have hD : dRatio (limitPhase (exponentialX ω) 1) z ≠ 0 := by
    rw [← (hasDerivAt_ratio (hω.analytic z hz)).deriv]
    exact hs q hq z hz he
  have main (m : ℕ) (hm : m = 0 ∨ m = 1) :
      (z^m * dRatio (limitPhase (exponentialX ω) 1) z).im ≠ 0 := by
    intro h0
    obtain ⟨n,_,ht⟩ := some_direction (E := ddRatio (limitPhase (exponentialX ω) 1) z) hi hD m hm
    obtain ⟨N,hN⟩ := exists_nat_one_div_lt (abs_pos.mpr ht)
    exact hn q n m N ⟨hω,z,⟨hz,hi⟩,he,h0,hN.le⟩
  exact ⟨hD,by simpa using main 0 (Or.inl rfl),by simpa using main 1 (Or.inr rfl)⟩

end SignLaws
