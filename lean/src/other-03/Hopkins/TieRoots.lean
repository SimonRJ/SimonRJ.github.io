import Hopkins.TieUpdate
import Hopkins.SimpleRoots
import Hopkins.TieEvent
import Hopkins.TieCount

/-!
# Distinct critical heights up to conjugacy

Two separate one-coordinate resamplings suffice. Simplicity holds almost
surely by the first-coordinate argument. At a tie of simple roots, each
resampling forces equality of the real parts of the corresponding powers.
The first and second powers determine the point up to conjugacy.
-/
namespace Hopkins
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate

theorem countable_tie_section {q k : ℕ} (hq : 0 < q) (hk : 0 < k)
    {ω : ℕ → ℝ} (hω : BoundedX ω) :
    {u : ℝ | u ∈ Ioc (0:ℝ) 1 ∧ Function.update ω k u ∈ TieEvent q k}.Countable := by
  have hh : AnalyticOnNhd ℂ (fun z : ℂ => z ^ k) (Metric.ball 0 1) :=
    analyticOnNhd_id.pow k
  have hc := countable_tie_shifts hω.analytic hh hq
  apply Set.Countable.mono _ (countable_coefficient_preimage hc (exponentialX ω k) hk)
  rintro u ⟨hu,he⟩
  have hb := bounded_update_at hω k u
  obtain ⟨z,hz,w,hw,_,_,hd,hez,hew,hnz,hnw,ht⟩ := (mem_tieEvent hb q k).mp he
  have gz := phase_update_germ hω hk u hz
  have gw := phase_update_germ hω hk u hw
  refine ⟨hu,z,hz,w,hw,(simpleAt_of_ne (hb.analytic z hz) hq hez hnz).transfer gz,
    (simpleAt_of_ne (hb.analytic w hw) hq hew hnw).transfer gw,?_,hd⟩
  unfold cost at ht ⊢
  rwa [gz.eq_of_nhds,gw.eq_of_nhds] at ht

theorem model_ae_no_tie_event {q k : ℕ} (hq : 0 < q) (hk : 0 < k) :
    ∀ᵐ ω ∂model, ω ∉ TieEvent q k :=
  ae_of_resample_at k (measurableSet_tieEvent q k)
    (ae_boundedX.mono fun _ hω => countable_tie_section hq hk hω)

theorem model_ae_no_ties :
    ∀ᵐ ω ∂model, ∀ q : ℕ, 0 < q →
      ∀ z ∈ Metric.ball (0:ℂ) 1, ∀ w ∈ Metric.ball (0:ℂ) 1,
      z * deriv (limitPhase (exponentialX ω) 1) z = (q:ℂ) →
      w * deriv (limitPhase (exponentialX ω) 1) w = (q:ℂ) →
      cost (limitPhase (exponentialX ω) 1) q z = cost (limitPhase (exponentialX ω) 1) q w →
      w = z ∨ w = conj z := by
  apply ae_all_iff.mpr
  intro q
  by_cases hq : 0 < q
  · filter_upwards [ae_boundedX,model_ae_simple,model_ae_no_tie_event hq Nat.one_pos,
      model_ae_no_tie_event hq (show 0 < 2 by decide)] with ω hω hs h1 h2
    intro _ z hz w hw hez hew ht
    have hnz : z ≠ 0 := by
      intro h
      rw [h,zero_mul] at hez
      exact Nat.cast_ne_zero.mpr hq.ne' hez.symm
    have hnw : w ≠ 0 := by
      intro h
      rw [h,zero_mul] at hew
      exact Nat.cast_ne_zero.mpr hq.ne' hew.symm
    have hsz := mt (multiple_critical_iff (hω.analytic z hz) hq hez).mpr (hs q hq z hz hez)
    have hsw := mt (multiple_critical_iff (hω.analytic w hw) hq hew).mpr (hs q hq w hw hew)
    have hp (k : ℕ) (hn : ω ∉ TieEvent q k) : (z^k).re = (w^k).re := by
      by_contra hd
      exact hn ((mem_tieEvent hω q k).mpr ⟨z,hz,w,hw,hnz,hnw,hd,hez,hew,hsz,hsw,ht⟩)
    exact conjugate_of_two_powers (hp 1 h1) (hp 2 h2)
  · exact Eventually.of_forall fun _ h => (hq h).elim

end Hopkins
