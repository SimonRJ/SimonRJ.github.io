import Hopkins.FrequencyPairs
import Hopkins.FrequencyNodes
import Hopkins.GridSmallBall
import Hopkins.FrequencyLower
import Hopkins.FrequencyPolynomial

/-!
# The polynomial and Fourier stages of the small box bound

The radial offsets are geometric. Every projected coefficient is an
exact product of a degree-forty polynomial, a radial term and a real
part of a unit complex power. The interval and radial estimates are
separate deterministic statements.
-/
namespace Hopkins
open Set Metric MeasureTheory Filter Topology
noncomputable section

theorem rich_frequency_grid :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ᶠ M : ℕ in atTop, ∀ ζ : ℂ, ‖ζ‖ = 1 →
      RichGrid M (freqWeight M ζ) c d := by
  obtain ⟨c,hc,hint⟩ := frequency_interval
  have ht : Tendsto (fun M : ℕ => (M:ℝ)^20) atTop atTop :=
    by simpa only [Function.comp_def,Nat.cast_pow] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_id.atTop_pow (by decide : 0 < (20:ℕ)) : Tendsto (fun n : ℕ => n^20) atTop atTop)
  refine ⟨c/2,Real.exp (-16)*c/320,by positivity,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ),ht.eventually (eventually_ge_atTop (2/c))]
    with M hM hM' ζ hζ a b hne
  obtain ⟨u,v,hu,hv,hc',hpoly⟩ := hint _ (frequencyVector_norm hne)
  have hn : 2 ≤ c * ((M^20:ℕ):ℝ) := by
    rw [Nat.cast_pow,mul_comm]
    exact (div_le_iff₀ hc).mp hM'
  obtain ⟨s,hcard,hs⟩ := frequency_pairs hc hn hu hv hc' hζ
  rw [Nat.cast_pow] at hcard
  refine ⟨s,hcard,?_⟩
  intro k hk
  obtain ⟨hlo,hhi,hc₀,hk'⟩ := hs k hk
  rw [Nat.cast_pow] at hk'
  rw [freqWeight_formula]
  apply frequency_lower hM hlo hhi hc hc₀
  rcases hk' with h|h
  · exact (hpoly _ h).1
  · have hp := (hpoly _ h).2
    rw [mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)] at hp
    exact hp

theorem point_box [Palette] :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ M : ℕ in atTop, ∀ ζ : ℂ, ‖ζ‖ = 1 →
      model.real {ω | ∀ i : Fin 40, |pointInc (freqNode M ζ i) (freqBase M ζ) ω| ≤ 1/(M:ℝ)^12}
        ≤ K/(M:ℝ)^40 := by
  obtain ⟨c,d,hc,hd,hr⟩ := rich_frequency_grid
  obtain ⟨K,hK,hbox⟩ := grid_box hc hd
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ),hbox,hr] with M hM h h₁ ζ hζ
  exact h (freqWeight M ζ) (fun i => pointInc (freqNode M ζ i) (freqBase M ζ))
    (h₁ ζ hζ) (fun i => measurable_pointInc _ _)
    (fun i => pointInc_limit (freqNode_norm hM hζ i) (freqBase_norm hM hζ))

end
end Hopkins
