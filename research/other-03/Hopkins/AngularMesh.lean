import Hopkins.FrequencyNodes
import Hopkins.FrequencyLower
import Hopkins.Mesh

/-!
# Almost sure control of the angular mesh

A mesh of order M²⁰ suffices to reach every point of the indicated
circle. The union bound costs that factor out of the pointwise M⁻⁴⁰
estimate. Borel–Cantelli then gives simultaneous control at all
sufficiently large dyadic scales.
-/
noncomputable section
namespace Hopkins
open MeasureTheory Filter

def incBad [Palette] (M : ℕ) (ζ : ℂ) : Set (ℕ → ℝ) :=
  {ω | ∀ i : Fin 40, |pointInc (freqNode M ζ i) (freqBase M ζ) ω| ≤ 1/(M:ℝ)^12}

theorem angular_mesh [Palette] {K : ℝ} (hK : 0 ≤ K)
    (hbox : ∀ᶠ M : ℕ in atTop, ∀ ζ : ℂ, ‖ζ‖ = 1 → model.real (incBad M ζ) ≤ K/(M:ℝ)^40) :
    ∀ᵐ ω ∂model, ∀ᶠ j : ℕ in atTop, let M := (2:ℕ)^j
      ∀ z : ℂ, ‖z‖ = 1 - 2/(M:ℝ)^20 → ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
        ‖freqBase M ζ - z‖ ≤ (1/(M:ℝ)^20)/16384 ∧ ω ∉ incBad M ζ := by
  classical
  have hmeshes (M : ℕ) : ∃ A : Finset ℂ, 2 ≤ M →
      (A.card : ℝ) ≤ 131072*(M:ℝ)^20 ∧ (∀ ζ ∈ A, ‖ζ‖ = 1) ∧
      ∀ z : ℂ, ‖z‖ = 1 - 2/(M:ℝ)^20 →
        ∃ ζ ∈ A, ‖freqBase M ζ - z‖ ≤ (1/(M:ℝ)^20)/16384 := by
    by_cases hM : 2 ≤ M
    · obtain ⟨A,hA⟩ := fine_mesh hM
      exact ⟨A,fun _ => hA⟩
    · exact ⟨∅,fun h => (hM h).elim⟩
  choose A hA using hmeshes
  let B (j : ℕ) := ⋃ ζ ∈ A (2^j), incBad (2^j) ζ
  have ht := Nat.tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 2)
  have hl := ht.eventually (eventually_ge_atTop (2:ℕ))
  have hB : ∀ᶠ j : ℕ in atTop, model.real (B j) ≤ 131072*K/(2:ℝ)^j := by
    filter_upwards [hl,ht.eventually hbox] with j hj hb
    let M : ℕ := 2^j
    obtain ⟨hc,hu,_⟩ := hA M hj
    have hm : 0 < M := by unfold M; positivity
    have hp (ζ : ℂ) (hζ : ζ ∈ A M) :
        model.real (incBad M ζ) ≤ K/((M:ℝ)^20)^2 := by
      rw [← pow_mul]
      exact hb ζ (hu ζ hζ)
    refine (finite_mesh_measure_le (by positivity) hK hc hp).trans ?_
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [show (M:ℝ) = 2^j by unfold M; push_cast; rfl]
    simpa only [pow_one] using
      (pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j))
        (by decide : (1:ℕ) ≤ 20))
  have hs : Summable (fun j => model.real (B j)) := by
    obtain ⟨k,hk⟩ := eventually_atTop.mp hB
    have hg : Summable (fun j : ℕ => 131072*K/(2:ℝ)^j) := by
      simpa only [div_eq_mul_inv,one_mul,inv_pow] using summable_geometric_two.mul_left (131072*K)
    apply (summable_nat_add_iff k).mp
    refine Summable.of_nonneg_of_le (fun _ => measureReal_nonneg)
      (fun j => hk (j+k) (Nat.le_add_left k j)) ((summable_nat_add_iff k).mpr hg)
  have he := ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hs
  have hf (j : ℕ) : ENNReal.ofReal (model.real (B j)) = model (B j) := ofReal_measureReal
  simp_rw [hf] at he
  have hfin : (∑' j, model (B j)) ≠ ⊤ := he ▸ ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_not_mem hfin] with ω hω
  filter_upwards [hω,hl] with j hj hm
  intro M z hz
  obtain ⟨_,hu,ha⟩ := hA M hm
  obtain ⟨ζ,hζ,hd⟩ := ha z hz
  exact ⟨ζ,hu ζ hζ,hd,fun h => hj (Set.mem_iUnion₂.mpr ⟨ζ,hζ,h⟩)⟩

end Hopkins
