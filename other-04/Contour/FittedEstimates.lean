import Contour.DirectLoss
import Contour.ShrinkingProbe
import AsymptoticScale
import AsymptoticDivisor
import LimitContour
import SchurCriterion
import Contour.Assembly
import VirtualDegree
import VirtualAction
import FermionGram
/-!
# A direct pointwise route for a single fitted row

Neither a sign condition nor a tail integral is an input here. The
remaining data are the scaled contour, centred estimates of its
logarithm, and pointwise losses on a covering by deleted sets.
-/
noncomputable section
variable [Contour.Tilt.Setup]
open MeasureTheory Finset UnitAddTorus
namespace Contour.Torus.Iterated.Fitted
open OPAC038 OPAC038.Torus OPAC038.Torus.Iterated OPAC038.Torus.Iterated.Fitted
open Reduction Shift WindowLaw Stage.ClippedProduct Stage.Volume PhaseSum Spin
open Tilt Tilt.Sweep Tilt.Growth
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

abbrev Space (a : Sample) := T (topDim a + 1) × T (tail a)
structure Bounds (a : Sample) (f : ℕ → ℕ) (B δ : ℝ) where
  D : Angles a
  L : ℝ
  big : 10^6 ≤ L
  t : ℝ
  s : Fin (tail a) → ℝ
  c : ℝ
  ht : 0 < t
  hs : ∀ i, 0 < s i
  hc : 0 < c
  tie : Tied D s
  db : D.b = t * L
  shrink : D.Shrinks δ
  dn : D.b ≤ δ/2000
  hw : ∀ i, s i * L ≤ δ/2000
  p : Pieces a
  meas : ∀ i, Measurable (p i)
  local_error : ∀ i x, ‖p i x‖ ≤ u a B * coordinateEnvelope (dim a) (first a) L i x
  log_error : ∀ z, active D L t z → HasLift (1 + diff f D L t c s p z) (budget a B L z)
  tiles : Deleted a → Set (Space a)
  cover : ∀ᵐ z, z ∈ (D.core (fun i => s i * L))ᶜ →
    ∃ J ∈ Labels.choices (Labels.Label a.fittedPlan.ks), z ∈ tiles J
  loss : ∀ J ∈ Labels.choices (Labels.Label a.fittedPlan.ks),
    Outside.Loss a J (traceRegion D t) L (massScale a t s c)
      (rawF a f D (rank_eq a)) (tiles J)

namespace Bounds
variable {a : Sample} {f : ℕ → ℕ} {B δ : ℝ} (h : Bounds a f B δ)
def region := h.D.core (fun i => h.s i * h.L)
def scalar := massScale a h.t h.s h.c
def mass := h.scalar * partitionProduct a (traceRegion h.D h.t) h.L
def stage := h.D.contour (rank_eq a)
def error (a : Sample) (δ : ℝ) := max (δ^2/3200) (2/(rt a.M)^2)

theorem positive : 0 < h.scalar := by
  have p : 0 < ∏ i, h.s i := prod_pos fun i _ => h.hs i
  have c := h.hc
  have t := h.ht
  unfold scalar massScale
  positivity

theorem mass_pos : 0 < h.mass := by
  obtain ⟨l,u⟩ := trace_boxes h.D h.ht h.db
  exact mul_pos h.positive (partition_pos _ _ _ h.big l u)

theorem exterior : Nonempty (Exterior a (rawF a f h.D (rank_eq a)) h.region h.mass) := by
  obtain ⟨l,u⟩ := trace_boxes h.D h.ht h.db
  exact Outside.exterior_of_loss h.big h.positive.le l u
    (density_measurable h.D (rank_eq a) a.ks a.n f) h.tiles h.loss h.cover

theorem core_box : h.region ⊆ h.D.smallBox δ :=
  fun _ hz => ⟨fun i => (hz.2.1 i).le.trans h.dn,fun i => (hz.2.2 i).le.trans (h.hw i)⟩

set_option maxHeartbeats 800000 in
def central (hb : 0 < B) (sm : Small a B) (hf : Profile a.n f) (one : 1 ≤ f 1) :
    Central (rawF a f h.D (rank_eq a)) h.region h.mass := by
  have he := of_lifts h.meas h.local_error h.log_error
  have hw (i) : h.s i * h.L ≤ 1/2 := (h.hw i).trans (by linarith only [h.shrink.hi])
  let data := from_factors f h.D h.t h.s h.c (byBlock a) (he.canonical hb h.big)
    hb sm h.ht h.hs h.hc h.db hw (he.factors hb h.big h.hc h.tie hf one)
  exact data.normalise.central hb sm

theorem relative (hb : 0 < B) (sm : Small a B) (hf : Profile a.n f) (one : 1 ≤ f 1) :
    OPAC038.Limit.Relative (Stage.density a.n f a.row a.ks h.stage) (Stage.pair h.stage)
      h.region h.mass ((rank a.row : ℝ)^2) (error a δ) := by
  obtain ⟨b,c⟩ := (h.central hb sm hf one).bounds h.mass_pos.le
  obtain ⟨tailbound⟩ := h.exterior
  have hm : MeasurableSet h.region := h.D.core_measurable _
  have hn := h.D.global_nodes (rank_eq a) h.shrink.small
  have hi := (Stage.moments_AB a.n f a.row a.ks h.stage a.len a.same).1
  refine ⟨h.mass_pos,hm,b,c,?_,?_,?_⟩
  · exact (tailbound.bound hm hi h.mass_pos.le).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) h.mass_pos.le)
  · intro z hz
    have near := h.D.node_error (rank_eq a) h.shrink z (h.core_box hz)
    exact (probe_error _ _ (fun i => (hn z i).1) near).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · intro z
    exact probe_global _ _ (fun i => (hn z i).1) (fun i => (hn z i).2)

end Bounds

end Contour.Torus.Iterated.Fitted
