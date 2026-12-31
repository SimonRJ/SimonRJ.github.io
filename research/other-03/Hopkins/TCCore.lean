import Hopkins.TCNear
import Hopkins.TCFarSharp
import Hopkins.TCAbstract
import Hopkins.FixedMargin

/-!
# Separate estimates on the core and the eight tail variables

The core assertion has no saddle data, coupled integral or character
as input. Its two exterior bounds are on absolute core densities. In
particular the far bound uses the division-free padded majorant.
-/
noncomputable section
namespace Hopkins
open MeasureTheory Filter Topology OPAC038 UnitAddTorus
attribute [local instance] Real.fact_zero_lt_one
attribute [local instance] circleMeasure circleProb

def tcWeight (B H : ℝ) : ℝ := Real.exp (B*(1+H))

def CoreTest (A : Layout) (L n : ℕ) (f : ℕ → ℕ) (ε η B D : ℝ) : Prop :=
  let r := A.H.length
  let μ := coreMeasure r
  let d := tailDegree A.first A.second L
  ∃ (Z : CoreTorus r → Fin r → ℂˣ) (J : CoreTorus r → ℂ)
    (S G : Set (CoreTorus r)) (H : CoreTorus r → ℝ) (R : CoreTorus r → ℕ → ℝ),
    let U := fun x => J x * symCore A L n f (Z x)
    let M := ∫ x in S, ‖U x‖ ∂μ
    let T := fun x => ‖J x‖ * farSharp A L n f (R x) (Z x)
    CoreMoments μ Z J ∧ MeasurableSet S ∧ MeasurableSet G ∧ S ⊆ G ∧
    0 < M ∧ M/2 ≤ (∫ x in S, (U x).re ∂μ) ∧
    (∀ x ∈ G, NearCore n f ε (H x) (Z x)) ∧ (∀ x ∈ S, H x ≤ η) ∧
    IntegrableOn (fun x => tcWeight B (H x) * ‖U x‖) (G \ S) μ ∧
    (∫ x in G \ S, tcWeight B (H x) * ‖U x‖ ∂μ) ≤ M/16 ∧
    (∀ x ∈ Gᶜ, ∀ i, ‖(Z x i:ℂ)⁻¹‖ ≤ 2) ∧
    (∀ x ∈ Gᶜ, ‖tracePower (Z x) 1‖ ≤ 2*(r:ℝ)) ∧
    (∀ x ∈ Gᶜ, ∀ k, 1 ≤ k → k ≤ d → 0 < omitOnes f d k → Real.exp (1/2) ≤ R x k) ∧
    IntegrableOn T Gᶜ μ ∧
    farFactor r n d * (∫ x in Gᶜ, T x ∂μ) ≤ Real.exp (-D * r) * M / 16

theorem NearCore.nonneg {d n : ℕ} {f : ℕ → ℕ} {ε H : ℝ} {z : Fin d → ℂˣ}
    (h : NearCore n f ε H z) : 0 ≤ H := by
  obtain ⟨u,δ,E,_,_,_,_,_,_,hh,_⟩ := h
  exact le_trans (by positivity) hh

private theorem tc_small_threshold {C Q : ℝ} (hC : 1 ≤ C) (hQ : 0 ≤ Q) :
    ∃ η > 0, ∀ (r : ℕ) (H : ℝ), 1/(r:ℝ) ≤ η → H ≤ η →
      Q*(H + 1/r) ≤ 1 ∧ 16*(Q*(H + 1/r))*C ≤ 1 := by
  have hc : 0 < C := zero_lt_one.trans_le hC
  let η := 1 / (32*(Q+1)*C)
  have hp : 0 < η := by unfold η; positivity
  refine ⟨η,hp,?_⟩
  intro r H hr hH
  have h₁ := mul_le_mul_of_nonneg_left (add_le_add hH hr) hQ
  have h₂ : 32*(Q+1)*C*η = 1 := by unfold η; field_simp
  constructor
  · have h₃ := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ (Q+1)*η)
    linarith only [h₁,h₂,h₃,hp,show 0 ≤ Q*η by positivity]
  · linarith only [h₂,mul_le_mul_of_nonneg_right h₁ hc.le,show 0 ≤ C*η by positivity]

private theorem tc_weight_bound {C Q H : ℝ} (hC : 1 ≤ C) (hQ : 0 ≤ Q)
    (hH : 0 ≤ H) {r : ℕ} (hr : 1 ≤ r) :
    C * Real.exp (Q*(H + 1/r)) ≤ tcWeight (C+Q) H := by
  have hc : C ≤ Real.exp C := by linarith only [Real.add_one_le_exp C]
  apply (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans
  rw [← Real.exp_add,tcWeight,Real.exp_le_exp]
  have h₁ := one_div_le_one_div_of_le zero_lt_one (Nat.one_le_cast.mpr hr : (1:ℝ) ≤ r)
  linarith only [mul_le_mul_of_nonneg_left h₁ hQ,
    mul_nonneg (zero_le_one.trans hC) hH]

variable {g g' : ℂ → ℂ} {q q' u v : ℝ} {s s' : ℂ} {a b C F : ℝ}

theorem tc_separate (ha : 0 ≤ a) (hb : 1 < b) (hab : a*b^2 < 1) (hF : 0 ≤ F)
    (hC : 1 ≤ C) :
    ∃ ε > 0, ∃ η > 0, ∃ B > 0, ∀ {A : Layout} {L n : ℕ} {f : ℕ → ℕ} {e P D : ℝ}
      {W : (Fin 8 → ℝ) → Fin 8 → ℂˣ} {K : (Fin 8 → ℝ) → ℂ}
      (hs : PeakWitness g q u s) (hs' : PeakWitness g' q' v s'),
      3 ≤ L → 0 < n → tailDegree A.first A.second L ≤ f 1 →
      32 ≤ (A.H.length:ℝ) → A.H.length ≤ n → 1/(A.H.length:ℝ) ≤ η →
      (∀ k, n < k → f k = 0) → (∑ k ∈ Finset.range n, f (k+1)) ≤ n →
      (∀ k, 1 ≤ k → (f k:ℝ) ≤ F*(A.H.length:ℝ)^2) →
      Real.exp (-D * A.H.length) ≤ P → TailTest A L f a C e P W K →
      CoreTest A L n f ε η B D → MarginAt hs hs' A L n f e P := by
  let Q := tcCost a b F
  have hQ : 0 ≤ Q := tcCost_nonneg ha hb.le hF
  obtain ⟨ε,hε,hε'⟩ := tc_near_core hb
  obtain ⟨η,hη,hη'⟩ := tc_small_threshold hC hQ
  refine ⟨ε,hε,η,hη,C+Q,by linarith,?_⟩
  intro A L n f e P D W K hs hs' hL hn hD hd hdn hsmall hfn hsum hf hp htail hcore
  have hr : 1 ≤ A.H.length := Nat.one_le_cast.mp (by linarith : (1:ℝ) ≤ A.H.length)
  have hP := (Real.exp_pos _).trans_le hp
  obtain ⟨Z,J,S,G,H,R,hz,hS,hG,hsub,hM,hmain,hgood,hcenter,hα,hmid,hi,h₁,hR,hint,hfar⟩ :=
    hcore
  have hnear (x) (hx : x ∈ G) :=
    tc_near hs hs' hL hn hD ha hb.le hab hP hF hd hfn hf htail
      (hε' hr (hgood x hx)) (J x)
  refine ⟨Z,J,S,hz,tc_abstract (symCore_integrable A L n hn f hz)
    (sym_extraction hs hs' A L n hn f hz).1 hS hG hsub hP hM hmain hα ?_ ?_ hmid ?_⟩
  · intro x hx
    have h := hη' _ _ hsmall (hcenter x hx)
    exact (hnear x (hsub hx)).2 h.1 h.2
  · intro x hx
    have hw := tc_weight_bound hC hQ (hgood x hx.1).nonneg hr
    exact (hnear x hx.1).1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hw hP.le) (norm_nonneg _))
  · exact (tc_far_sharp_integral hs hs' A L n hn f R hL hr hdn hsum hD hG hz hi h₁ hR hint).trans
      (hfar.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hp hM.le) (by norm_num)))
end Hopkins
