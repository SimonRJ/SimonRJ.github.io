import Hopkins.MaximalBranch
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Local analytic normal form at a simple critical point

The logarithm is taken after division by the nonzero critical value, so
its argument is near one. Two analytic divided differences extract the
quadratic factor. A local inverse of the squaring map supplies an analytic
square root of the remaining nonvanishing factor, without any restriction
on its argument at the centre.
-/
namespace Hopkins
open Filter Topology Set

private theorem log_ratio_critical {F : ℂ → ℂ} {z : ℂ}
    (ha : AnalyticAt ℂ F z) (hn : F z ≠ 0)
    (h1 : deriv F z = 0) (h2 : deriv (deriv F) z ≠ 0) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G z ∧ G z = 0 ∧ deriv G z = 0 ∧
      deriv (deriv G) z ≠ 0 ∧ ∀ᶠ u in 𝓝 z, F u = F z * Complex.exp (-G u) := by
  let G := fun u => -Complex.log (F u / F z)
  have hr : AnalyticAt ℂ (fun u => F u / F z) z :=
    ha.div (analyticAt_const (v := F z)) hn
  have h0 : F z / F z ∈ Complex.slitPlane := by rw [div_self hn]; exact Complex.one_mem_slitPlane
  have hl : DifferentiableOn ℂ Complex.log Complex.slitPlane :=
    fun _ h => (Complex.differentiableAt_log h).differentiableWithinAt
  have hg : AnalyticAt ℂ G z :=
    ((hl.analyticAt (Complex.isOpen_slitPlane.mem_nhds h0)).comp
      (f := fun u => F u / F z) hr).neg
  have he : deriv G =ᶠ[𝓝 z] fun u => -(deriv F u / F u) := by
    filter_upwards [ha.eventually_analyticAt,
      hr.continuousAt.eventually (Complex.isOpen_slitPlane.eventually_mem h0)] with u hu hu'
    exact ((hu.differentiableAt.hasDerivAt.div_const (F z)).clog hu').neg.deriv.trans
      (congrArg Neg.neg (div_div_div_cancel_right₀ hn _ _))
  refine ⟨G,hg,by simp [G,div_self hn],?_,?_,?_⟩
  · rw [he.eq_of_nhds,h1,zero_div,neg_zero]
  · rw [he.deriv_eq, (ha.deriv.differentiableAt.hasDerivAt.div
      ha.differentiableAt.hasDerivAt hn).neg.deriv,h1,zero_mul,sub_zero]
    exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero h2 hn) (pow_ne_zero _ hn))
  · filter_upwards [ha.continuousAt.eventually_ne hn] with u hu
    dsimp only [G]
    rw [neg_neg,Complex.exp_log (div_ne_zero hu hn),mul_div_cancel₀ _ hn]

private theorem quadratic_factor {G : ℂ → ℂ} {z : ℂ}
    (ha : AnalyticAt ℂ G z) (h0 : G z = 0)
    (h1 : deriv G z = 0) (h2 : deriv (deriv G) z ≠ 0) :
    ∃ B : ℂ → ℂ, AnalyticAt ℂ B z ∧ B z ≠ 0 ∧
      ∀ u, G u = (u-z)^2 * B u := by
  let A := dslope G z
  let B := dslope A z
  have hA : AnalyticAt ℂ A z := by
    obtain ⟨p,hp⟩ := ha
    exact ⟨p.fslope,hp.has_fpower_series_dslope_fslope⟩
  have hB : AnalyticAt ℂ B z := by
    obtain ⟨p,hp⟩ := hA
    exact ⟨p.fslope,hp.has_fpower_series_dslope_fslope⟩
  have he (u : ℂ) : G u = (u-z) * A u := by
    simpa only [A,smul_eq_mul,h0,sub_zero] using (sub_smul_dslope G z u).symm
  have he' (u : ℂ) : A u = (u-z) * B u := by
    have hv : A z = 0 := (dslope_same G z).trans h1
    simpa only [B,smul_eq_mul,hv,sub_zero] using (sub_smul_dslope A z u).symm
  have hd : deriv G =ᶠ[𝓝 z] fun u => A u + (u-z) * deriv A u := by
    have eq : G = fun u => (u-z) * A u := funext he
    filter_upwards [hA.eventually_analyticAt] with u hu
    exact (congrArg (fun f : ℂ → ℂ => deriv f u) eq).trans
      ((((hasDerivAt_id' u).sub_const z).mul hu.differentiableAt.hasDerivAt).deriv.trans
        (by rw [one_mul]))
  refine ⟨B,hB,?_,fun u => by rw [he u,he' u,sq,mul_assoc]⟩
  intro hb
  have hn : deriv A z = 0 := (dslope_same A z).symm.trans hb
  apply h2
  rw [hd.deriv_eq,(hA.differentiableAt.hasDerivAt.add
    (((hasDerivAt_id' z).sub_const z).mul hA.deriv.differentiableAt.hasDerivAt)).deriv]
  simp [hn]

private theorem analytic_sqrt_factor {B : ℂ → ℂ} {z : ℂ}
    (hB : AnalyticAt ℂ B z) (hn : B z ≠ 0) :
    ∃ D : ℂ → ℂ, AnalyticAt ℂ D z ∧ D z ≠ 0 ∧ ∀ᶠ u in 𝓝 z, D u ^ 2 = B u := by
  let d := Complex.exp (Complex.log (B z) / 2)
  have hd : d ^ 2 = B z := by
    unfold d
    rw [sq,← Complex.exp_add,add_halves,Complex.exp_log hn]
  have hd' : d ≠ 0 := Complex.exp_ne_zero _
  have ha : AnalyticAt ℂ (fun u : ℂ => u^2) d := analyticAt_id.pow 2
  have hp : deriv (fun u : ℂ => u^2) d ≠ 0 := by
    rw [((hasDerivAt_id' d).pow 2).deriv]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hd')) one_ne_zero
  obtain ⟨ψ,hψ,_,hr,hg⟩ := local_analytic_inverse ha hp
  rw [hd] at hψ hr hg
  exact ⟨ψ ∘ B,hg.comp hB,by rw [Function.comp_apply,hψ]; exact hd',
    hB.continuousAt.tendsto.eventually hr⟩

theorem morse_chart {F : ℂ → ℂ} {z : ℂ} (ha : AnalyticAt ℂ F z)
    (hn : F z ≠ 0) (h1 : deriv F z = 0) (h2 : deriv (deriv F) z ≠ 0) :
    ∃ v U : ℂ → ℂ, AnalyticAt ℂ v z ∧ v z = 0 ∧ deriv v z ≠ 0 ∧
      (∀ᶠ u in 𝓝 z, F u = F z * Complex.exp (-(v u ^ 2))) ∧
      AnalyticAt ℂ U 0 ∧ U 0 = z ∧ deriv U 0 ≠ 0 ∧
      (∀ᶠ u in 𝓝 z, U (v u) = u) ∧ (∀ᶠ t in 𝓝 (0:ℂ), v (U t) = t) ∧
      ∀ᶠ t in 𝓝 (0:ℂ), F (U t) = F z * Complex.exp (-(t^2)) := by
  obtain ⟨G,hG,h0,hg,hg',he⟩ := log_ratio_critical ha hn h1 h2
  obtain ⟨B,hB,hb,hb'⟩ := quadratic_factor hG h0 hg hg'
  obtain ⟨D,hD,hd,hd'⟩ := analytic_sqrt_factor hB hb
  let v := fun u => (u-z) * D u
  have hv : AnalyticAt ℂ v z := (analyticAt_id.sub (analyticAt_const (v := z))).mul hD
  have hv0 : v z = 0 := by simp [v]
  have hv' : deriv v z ≠ 0 := by
    unfold v
    rw [(((hasDerivAt_id' z).sub_const z).mul hD.differentiableAt.hasDerivAt).deriv]
    simpa using hd
  have hvf : ∀ᶠ u in 𝓝 z, F u = F z * Complex.exp (-(v u ^ 2)) := by
    filter_upwards [he,hd'] with u hu hd''
    rw [hu,hb' u,← hd'',← mul_pow]
  obtain ⟨U,hu,hl,hr,hU⟩ := local_analytic_inverse hv hv'
  rw [hv0] at hu hr hU
  refine ⟨v,U,hv,hv0,hv',hvf,hU,hu,?_,hl,hr,?_⟩
  · have h := (hv.differentiableAt.hasDerivAt.comp_of_eq 0
      hU.differentiableAt.hasDerivAt hu.symm).deriv
    have hi : v ∘ U =ᶠ[𝓝 (0:ℂ)] id := hr
    rw [hi.deriv_eq,deriv_id] at h
    exact right_ne_zero_of_mul (h.symm.trans_ne one_ne_zero)
  · have ht := hU.continuousAt.tendsto
    rw [hu] at ht
    filter_upwards [ht.eventually hvf,hr] with t ht' hr'
    rw [ht',hr']

end Hopkins
