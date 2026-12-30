import Hopkins.InverseBase
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Schwarz

/-!
# The largest inverse branch on a centred disk

The analyticity and derivative condition are only required near zero for
the initial inverse. Branches agree on overlaps by uniqueness near zero
and analytic continuation. Their union is a branch with maximal radius,
because the Schwarz inequality applied at the centre bounds all radii.
-/
namespace Hopkins
open Set Metric Filter Topology

theorem local_analytic_inverse {F : ℂ → ℂ} {z : ℂ} (hg : AnalyticAt ℂ F z)
    (hd : deriv F z ≠ 0) :
    ∃ φ : ℂ → ℂ, φ (F z) = z ∧ (∀ᶠ u in 𝓝 z, φ (F u) = u) ∧
      (∀ᶠ w in 𝓝 (F z), F (φ w) = w) ∧ AnalyticAt ℂ φ (F z) := by
  have ha : HasStrictDerivAt F (deriv F z) z := hg.hasStrictFDerivAt.hasStrictDerivAt
  have hi := ha.hasStrictFDerivAt_equiv hd
  let φ := ha.localInverse F (deriv F z) z hd
  have hl : ∀ᶠ u in 𝓝 z, φ (F u) = u := hi.eventually_left_inverse
  refine ⟨φ,hi.localInverse_apply_image,hl,hi.eventually_right_inverse,?_⟩
  have he : ∀ᶠ w in 𝓝 (F z), DifferentiableAt ℂ φ w := by
    rw [← ha.map_nhds_eq hd, eventually_map]
    filter_upwards [hg.eventually_analyticAt,hg.deriv.continuousAt.eventually_ne hd,
      hl.eventually_nhds] with u hu hu' hu''
    have hs : HasStrictDerivAt F (deriv F u) u := hu.hasStrictFDerivAt.hasStrictDerivAt
    exact (hs.to_local_left_inverse hu' hu'').hasDerivAt.differentiableAt
  have he' : DifferentiableOn ℂ φ {w | DifferentiableAt ℂ φ w} :=
    fun _ h => DifferentiableAt.differentiableWithinAt h
  exact he'.analyticAt he

private theorem exists_small_branch {F : ℂ → ℂ} (hg : AnalyticAt ℂ F 0)
    (hf : F 0 = 0) (hd : deriv F 0 ≠ 0) :
    ∃ R ψ, DiskBranch F ψ R := by
  obtain ⟨φ,hφ,_,hr,ha⟩ := local_analytic_inverse hg hd
  rw [hf] at hφ hr ha
  have hm : ∀ᶠ w in 𝓝 (0:ℂ), φ w ∈ ball (0:ℂ) 1 :=
    ha.continuousAt.tendsto.eventually
      (isOpen_ball.eventually_mem (hφ.symm ▸ mem_ball_self zero_lt_one))
  obtain ⟨R,hR,h⟩ := Metric.eventually_nhds_iff.mp (ha.eventually_analyticAt.and (hm.and hr))
  exact ⟨R,φ,hR,fun _ hw => (h hw).1.differentiableAt.differentiableWithinAt,
    fun _ hw => (h hw).2.1,fun _ hw => (h hw).2.2⟩

private theorem branch_origin {F ψ : ℂ → ℂ} {R : ℝ} (hf : ∀ x, F x = 0 ↔ x = 0)
    (hb : DiskBranch F ψ R) : ψ 0 = 0 :=
  (hf _).mp (hb.2.2.2 _ (mem_ball_self hb.1))

theorem diskBranch_radius_le {F ψ : ℂ → ℂ} {R : ℝ} (hg : AnalyticAt ℂ F 0)
    (hf : ∀ x, F x = 0 ↔ x = 0) (hd : deriv F 0 = 1)
    (hb : DiskBranch F ψ R) : R ≤ 1 := by
  have h0 := branch_origin hf hb
  have hin : ball (0:ℂ) R ∈ 𝓝 (0:ℂ) := ball_mem_nhds _ hb.1
  have hp := hb.2.1.differentiableAt hin
  have he : (F ∘ ψ) =ᶠ[𝓝 0] id := by
    filter_upwards [hin] with w hw
    exact hb.2.2.2 w hw
  have hc := (hg.differentiableAt.hasDerivAt.comp_of_eq _ hp.hasDerivAt h0.symm).deriv
  rw [he.deriv_eq,deriv_id,hd,one_mul] at hc
  have hs := Complex.norm_deriv_le_div_of_mapsTo_ball hb.2.1
    (show MapsTo ψ (ball 0 R) (ball (ψ 0) 1) by rw [h0];exact hb.2.2.1) hb.1
  rw [← hc,norm_one,le_div_iff₀ hb.1,one_mul] at hs
  exact hs

theorem diskBranch_agree {F φ ψ : ℂ → ℂ} {R S : ℝ} (hg : AnalyticAt ℂ F 0)
    (hf : ∀ x, F x = 0 ↔ x = 0) (hd : deriv F 0 ≠ 0)
    (hφ : DiskBranch F φ R) (hψ : DiskBranch F ψ S) :
    EqOn φ ψ (ball (0:ℂ) R ∩ ball 0 S) := by
  obtain ⟨v,_,hl,_,_⟩ := local_analytic_inverse hg hd
  have hv {ρ : ℝ} {u : ℂ → ℂ} (hu : DiskBranch F u ρ) : u =ᶠ[𝓝 0] v := by
    have hB := ball_mem_nhds (0:ℂ) hu.1
    have ht : Tendsto u (𝓝 0) (𝓝 0) := by
      simpa only [branch_origin hf hu] using (hu.2.1.differentiableAt hB).continuousAt.tendsto
    filter_upwards [ht.eventually hl,hB] with w hw hw'
    rw [hu.2.2.2 w hw'] at hw
    exact hw.symm
  apply ((hφ.2.1.analyticOnNhd isOpen_ball).mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    ((hψ.2.1.analyticOnNhd isOpen_ball).mono inter_subset_right)
    ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    ⟨mem_ball_self hφ.1,mem_ball_self hψ.1⟩
  exact (hv hφ).trans (hv hψ).symm

/-- Take the union of the compatible branches. No boundary value at
the supremal radius is needed for this construction. -/
theorem maximal_branch {F : ℂ → ℂ} (hg : AnalyticAt ℂ F 0)
    (hf : ∀ x, F x = 0 ↔ x = 0) (hd : deriv F 0 = 1) :
    ∃ R ψ, DiskBranch F ψ R ∧ ∀ S φ, DiskBranch F φ S → S ≤ R := by
  classical
  let A : Set ℝ := {S | ∃ φ, DiskBranch F φ S}
  have hd' : deriv F 0 ≠ 0 := hd ▸ one_ne_zero
  obtain ⟨S₀,φ₀,hφ₀⟩ := exists_small_branch hg ((hf 0).mpr rfl) hd'
  have hm : S₀ ∈ A := ⟨φ₀,hφ₀⟩
  have hA : A.Nonempty := ⟨S₀,hm⟩
  have hu : BddAbove A := by
    refine ⟨1,?_⟩
    rintro S ⟨φ,hφ⟩
    exact diskBranch_radius_le hg hf hd hφ
  let R := sSup A
  have positive : 0 < R := hφ₀.1.trans_le (le_csSup hu hm)
  have patch (w : ℂ) : ∃ v : ℂ, ∀ S φ, DiskBranch F φ S → w ∈ ball (0:ℂ) S → v = φ w := by
    by_cases hw : w ∈ ball (0:ℂ) R
    · obtain ⟨S,⟨φ,hφ⟩,hs⟩ := exists_lt_of_lt_csSup hA (mem_ball_zero_iff.mp hw)
      exact ⟨φ w,fun _ _ hψ h => diskBranch_agree hg hf hd' hφ hψ
        ⟨mem_ball_zero_iff.mpr hs,h⟩⟩
    · refine ⟨0,fun S φ hφ hs => ?_⟩
      exact (hw (ball_subset_ball (le_csSup hu (show S ∈ A from ⟨φ,hφ⟩)) hs)).elim
  choose ψ hψ using patch
  have localData (w : ℂ) (hw : w ∈ ball (0:ℂ) R) :
      DifferentiableAt ℂ ψ w ∧ ψ w ∈ ball (0:ℂ) 1 ∧ F (ψ w) = w := by
    obtain ⟨S,⟨φ,hφ⟩,hs⟩ := exists_lt_of_lt_csSup hA (mem_ball_zero_iff.mp hw)
    have hw' := mem_ball_zero_iff.mpr hs
    have hn := isOpen_ball.mem_nhds hw'
    have he : ψ =ᶠ[𝓝 w] φ := by
      filter_upwards [hn] with v hv
      exact hψ v S φ hφ hv
    refine ⟨(hφ.2.1.differentiableAt hn).congr_of_eventuallyEq he,?_⟩
    rw [he.eq_of_nhds]
    exact ⟨hφ.2.2.1 hw',hφ.2.2.2 w hw'⟩
  exact ⟨R,ψ,⟨positive,fun w hw => (localData w hw).1.differentiableWithinAt,
    fun w hw => (localData w hw).2.1, fun w hw => (localData w hw).2.2⟩,
    fun S φ hφ => le_csSup hu (show S ∈ A from ⟨φ,hφ⟩)⟩

/-- The maximal inverse disk for the map z ↦ z exp(−g(z)/q). -/
theorem exists_maximal_branch {g : ℂ → ℂ} {q : ℕ}
    (hg : AnalyticOnNhd ℂ g (ball 0 1)) (hg0 : g 0 = 0) (_hq : 0 < q) :
    ∃ R ψ, DiskBranch (inverseMap g q) ψ R ∧
      ∀ S φ, DiskBranch (inverseMap g q) φ S → S ≤ R := by
  have h0 := mem_ball_self (x := (0:ℂ)) zero_lt_one
  apply maximal_branch (inverseMap_analytic hg q 0 h0)
  · intro x
    simp [inverseMap, Complex.exp_ne_zero]
  · simp [inverseMap_deriv hg q h0,hg0]

end Hopkins
