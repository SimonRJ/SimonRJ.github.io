import Contour.AllRatios
import Hopkins.Contour.PatternCore

/-! The pattern estimate for the rows of Section 2 at every large degree. -/
noncomputable section
open Real Filter Topology
namespace Contour.AllRatios
open Tilt Tilt.Sweep Tilt.Growth
open OPAC038 (Profile)
open OPAC038.Tilt.ExactDegree (lengthScale)

/-- All block sizes of the rows of Section 2 are at least m. -/
def Floor (γ : ℝ) (n : ℕ) (m : ℝ) : Prop :=
  ∀ t, OPAC038.AllScale.Chain γ n (OPAC038.AllScale.N n+OPAC038.AllScale.B n) t →
    m ≤ OPAC038.AllScale.N n ∧ m ≤ OPAC038.AllScale.B n ∧ ∀ b ∈ t, m ≤ (b:ℝ)

theorem setup_pattern [Setup] (hs : Setup.share = part) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ u : ℕ in atTop, ∀ n, Setup.scale (index u) = lengthScale n →
      rt (Nat.sqrt n) = √(n:ℝ) → ∀ row, OPAC038.AllScale.Constructed gam n row →
      ∀ f, Profile n f → OPAC038.Tilt.ExactDegree.excluded n f = false →
        ∀ m, Floor gam n m →
          Nonempty (CorePattern n row (OPAC038.WindowLaw.rank row) f (OPAC038.AllScale.N n) m ε η) := by
  obtain ⟨m,q,H⟩ := Torus.Iterated.Fitted.Outside.pattern_uniform hε hη
  obtain ⟨b,C⟩ := eventually_atTop.1 ((regular_columns hs).and
    (OPAC038.AllScale.ready gam_pos gam_lt))
  filter_upwards [eventually_ge_atTop (Saddle.threshold+q+m+b+64)] with u hu
  intro n eq e row hr f hf ok v fl
  have S := sampling_at (by unfold index; omega : 64 ≤ index u) eq e
  have sq : u ≤ Nat.sqrt n := by
    have a := (size_bracket S).1
    have c := Nat.lt_two_pow_self (n:=u)
    have d := Nat.pow_le_pow_right (by decide : 0 < 2) (by unfold index; omega : u ≤ 8*index u-3)
    omega
  have hn : Nat.sqrt n ≤ n := Nat.sqrt_le_self n
  obtain ⟨R,r⟩ := C n (by omega)
  have reg := R (index u) (Nat.sqrt n) eq e f hf ok
  obtain ⟨a,rfl,rfl,ha,rfl⟩ := Shift.sample_of_row (by omega : Saddle.threshold ≤ u) S r hr
  rw [← ha] at reg e
  have hl : 0 ≤ log (rt a.M) :=
    (by norm_num : (0:ℝ) ≤ 10000^3).trans (log_large a.h a.S).1
  have eN : Saddle.startBlock a.M = OPAC038.AllScale.N a.n := by
    rw [Saddle.startBlock,Shift.index_scale e,OPAC038.AllScale.N]
  have eB := Shift.second_scale e hl
  have g := Shift.chain_scale e hl a.g.follows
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
  have out := H a (by omega) (by omega) f hf reg v low
  rwa [show Torus.Iterated.Fitted.N a = OPAC038.AllScale.N a.n from eN] at out

/-- Uniform contour data at every fixed ratio below one. -/
theorem core_patterns (γ : ℝ) (hg : 0 < γ) (hu : γ < 1) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ row, OPAC038.AllScale.Constructed γ n row →
      ∀ f, Profile n f → OPAC038.Tilt.ExactDegree.excluded n f = false →
        ∀ m, Floor γ n m →
          Nonempty (CorePattern n row (OPAC038.WindowLaw.rank row) f (OPAC038.AllScale.N n) m ε η) := by
  apply select γ hg hu
  intro S hγ hs
  subst hγ
  exact @setup_pattern S hs ε η hε hη

end Contour.AllRatios
