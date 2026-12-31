import Contour.AllRatios
import Hopkins.Contour.PatternCore

/-! The pattern estimate for the rows of Section 2 at every large degree. -/
noncomputable section
open Real Filter Topology
namespace Contour.AllRatios
open Tilt Tilt.Sweep Tilt.Growth
open OPAC038 (Profile)
open OPAC038.Tilt.ExactDegree (lengthScale)

/-- All block sizes of the rows with the scale of `n` are at least m. -/
def Floor (γ : ℝ) (n : ℕ) (m : ℝ) : Prop :=
  ∀ t, OPAC038.AllScale.Chain γ n (OPAC038.AllScale.N n+OPAC038.AllScale.B n) t →
    m ≤ OPAC038.AllScale.N n ∧ m ≤ OPAC038.AllScale.B n ∧ ∀ b ∈ t, m ≤ (b:ℝ)

theorem setup_pattern [Setup] {c : ℕ} {G : ℕ → (ℕ → ℕ) → Prop} (sup : Supply c G)
    (hc : col = c) (hs : Setup.share = part/(c:ℝ)^4) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ u : ℕ in atTop, ∀ n, Setup.scale (index u) = colScale c n →
      rt (Nat.sqrt (c*n)) = √((c:ℝ)*n) → ∀ row, Shift.Constructed c gam n row →
      ∀ f, Profile n f → G n f → ∀ m, Floor gam (c*n) m →
          Nonempty (CorePattern n row (OPAC038.WindowLaw.rank row) f
            (OPAC038.AllScale.N (c*n)) m ε η
            ⌊(√((c*n:ℕ):ℝ))^((17:ℝ)/20)⌋₊) := by
  obtain ⟨m,q,H⟩ := Torus.Iterated.Fitted.Outside.pattern_uniform hε hη
  filter_upwards [setup_sample sup hc hs m q] with u U
  intro n eq e row hr f hf ok v fl
  subst hc
  obtain ⟨a,rfl,rfl,rfl,ha,hm,hq,reg⟩ := U n eq e row hr f hf ok
  rw [← ha] at e
  have e' : rt a.M = √((col*a.n:ℕ):ℝ) := by rw [e]; push_cast; rfl
  have hl : 0 ≤ log (rt a.M) :=
    (by norm_num : (0:ℝ) ≤ 10000^3).trans (log_large a.h a.S).1
  have eN : Saddle.startBlock a.M = OPAC038.AllScale.N (col*a.n) := by
    rw [Saddle.startBlock,Shift.index_scale e',OPAC038.AllScale.N]
  have eB := Shift.second_scale e' hl
  have g := Shift.chain_scale e' hl a.g.follows
  rw [show 2^firstIndex a.M = Saddle.startBlock a.M from rfl,eN,eB] at g
  obtain ⟨x,y,z⟩ := fl a.L g
  have ks : a.fittedPlan.ks = Saddle.startBlock a.M :: second a.M :: a.L :=
    congrArg (fun t => 2^firstIndex a.M :: second a.M :: t)
      (Saddle.analyticHeights a.h a.S a.g).shape
  have low' : ∀ b ∈ a.fittedPlan.ks, v ≤ (b:ℝ) := by
    rw [ks]
    intro b mem
    rw [List.mem_cons,List.mem_cons] at mem
    rcases mem with h|h|h
    · rw [h,eN]; exact x
    · rw [h,eB]; exact y
    · exact z _ h
  have low : ∀ i, v ≤ (a.fittedPlan.ks.get i:ℝ) := fun i => low' _ (List.get_mem _ i)
  have out := H a hm hq f hf reg v low
  rwa [show Torus.Iterated.Fitted.N a = OPAC038.AllScale.N (col*a.n) from eN] at out

/-- Uniform contour data at every fixed ratio below one and every number of colours. -/
theorem colour_patterns {c : ℕ} (hc : 0 < c) {G : ℕ → (ℕ → ℕ) → Prop} (sup : Supply c G)
    (γ : ℝ) (hg : 0 < γ) (hu : γ < 1) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ row, Shift.Constructed c γ n row →
      ∀ f, Profile n f → G n f → ∀ m, Floor γ (c*n) m →
          Nonempty (CorePattern n row (OPAC038.WindowLaw.rank row) f
            (OPAC038.AllScale.N (c*n)) m ε η
            ⌊(√((c*n:ℕ):ℝ))^((17:ℝ)/20)⌋₊) := by
  apply select c hc γ hg hu
  intro S hγ h hs
  subst hγ
  exact @setup_pattern S c G sup h hs ε η hε hη

/-- Uniform contour data at every fixed ratio below one. -/
theorem core_patterns (γ : ℝ) (hg : 0 < γ) (hu : γ < 1) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ row, OPAC038.AllScale.Constructed γ n row →
      ∀ f, Profile n f → OPAC038.Tilt.ExactDegree.excluded n f = false →
        ∀ m, Floor γ n m →
          Nonempty (CorePattern n row (OPAC038.WindowLaw.rank row) f (OPAC038.AllScale.N n) m ε η
            ⌊(√(n:ℝ))^((17:ℝ)/20)⌋₊) := by
  filter_upwards [colour_patterns one_pos supply_one γ hg hu hε hη] with n H
  intro row hr f hf ok m fl
  have := H row ((Shift.constructed_one _ _ _).mpr hr) f hf ok m (by rwa [one_mul])
  rwa [one_mul] at this

end Contour.AllRatios
