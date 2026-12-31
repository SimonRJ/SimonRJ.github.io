import Hopkins.Contour.PatternNodes
import Hopkins.Contour.PatternRuns

/-! The contour data for one column, in the coordinates of a single torus,
with a separate mass bound for every set of exceptional labels. -/
noncomputable section
variable [Contour.Tilt.Setup]
open MeasureTheory Finset UnitAddTorus Real Metric
namespace Contour.Torus.Iterated.Fitted.Outside
open OPAC038 OPAC038.Torus OPAC038.Torus.Iterated OPAC038.Torus.Iterated.Fitted OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

/-- The labels of the core as positions in the blocks. -/
def flatLabels (a : Sample) : Fin (rank a.row) ≃ Key (width a) :=
  (physicalEquiv a).trans (Equiv.sigmaCongrRight fun i => finCongr (width_eq a i).symm)

def flat (a : Sample) : T (rank a.row) ≃ᵐ Circles a :=
  (angularFlat (width a) (flatLabels a)).symm

theorem flat_preserving (a : Sample) : MeasurePreserving (flat a) :=
  (angularFlat_volume (width a) (flatLabels a)).symm _

def whole (a : Sample) : T (rank a.row) ≃ᵐ Space a := (flat a).trans (pack a)

theorem whole_preserving (a : Sample) : MeasurePreserving (whole a) :=
  (pack_preserving a).comp (flat_preserving a)

theorem deleted_positions (a : Sample) (J K : Deleted a)
    (h : physicalDeleted a J = physicalDeleted a K) : J = K := by
  ext q
  obtain ⟨k,rfl⟩ := (physicalEquiv a).surjective q
  have := congrArg (k ∈ ·) h
  simpa [physicalDeleted,physicalEquiv] using this

theorem deleted_surjective (a : Sample) (b : Finset (Fin (rank a.row))) :
    ∃ J : Deleted a, physicalDeleted a J = b := by
  refine ⟨b.map (physicalEquiv a).toEmbedding,?_⟩
  ext k
  simp only [physicalDeleted,mem_filter,mem_univ,true_and,mem_map]
  constructor
  · rintro ⟨u,hu,e⟩
    rwa [← (physicalEquiv a).injective e]
  · exact fun h => ⟨k,h,rfl⟩

theorem price_low (a : Sample) (J : Deleted a) {m : ℝ}
    (h : ∀ i, m ≤ (a.fittedPlan.ks.get i:ℝ)) : m*J.card ≤ Iterated.price (a:=a) J := by
  rw [mul_comm,← nsmul_eq_mul]
  exact card_nsmul_le_sum _ _ _ fun j _ => h j.1

namespace Geometry
variable (g : Geometry a)

theorem scaledEntry_measurable (i : Index a) (v : Fin (a.fittedPlan.ks.get i)) :
    Measurable fun x : Circles a => g.scaledEntry x i v := by
  change Fin (a.tail.length+1) at i
  induction i using Fin.cases with
  | zero =>
    change Measurable fun x : Circles a =>
      Clipped.rel (x (first a) (Fin.cast (dim_top a).symm v) - g.D.centre (x (first a))) / g.t
    have h : Measurable fun x : Circles a => x (first a) := measurable_pi_apply _
    have h1 : Measurable fun x : Circles a => x (first a) (Fin.cast (dim_top a).symm v) :=
      (measurable_pi_apply (Fin.cast (dim_top a).symm v)).comp h
    exact (fixed_rel_measurable.comp (h1.sub (g.D.centre_measurable.comp h))).div_const _
  | succ i =>
    change Measurable fun x : Circles a =>
      Clipped.rel (x i.succ (Fin.cast (suffix_size a i).symm v)) / g.s i
    have h : Measurable fun x : Circles a => x i.succ := measurable_pi_apply _
    have h1 : Measurable fun x : Circles a => x i.succ (Fin.cast (suffix_size a i).symm v) :=
      (measurable_pi_apply (Fin.cast (suffix_size a i).symm v)).comp h
    exact (fixed_rel_measurable.comp h1).div_const _

theorem savedEntry_measurable (i : Index a) (v : Fin (a.fittedPlan.ks.get i)) :
    Measurable fun x : Circles a => g.savedEntry x i v := by
  classical
  unfold savedEntry
  refine Measurable.ite ?_ measurable_const
    (Complex.measurable_ofReal.comp (g.scaledEntry_measurable i v))
  have e : {x : Circles a | v ∈ deletedIn a (g.deleted x) i} =
      ⋃ J : Deleted a, ⋃ _ : v ∈ deletedIn a J i, {x | g.deleted x = J} := by
    ext x
    simp
  rw [e]
  exact MeasurableSet.iUnion fun J => MeasurableSet.iUnion fun _ => g.deleted_measurable J
end Geometry

theorem ext_measurable (u : Disk R) : Measurable (Coupled.ext u) := by
  classical
  have e : Coupled.ext u = (closedBall (0:ℂ) (16*R)).piecewise (Coupled.ext u) (fun _ => 0) := by
    funext z
    by_cases h : z ∈ closedBall (0:ℂ) (16*R)
    · rw [Set.piecewise_eq_of_mem _ _ _ h]
    · rw [Set.piecewise_eq_of_not_mem _ _ _ h,Coupled.ext,dif_neg h]
  rw [e]
  exact (Coupled.ext_cont u).measurable_piecewise continuousOn_const measurableSet_closedBall

theorem fittedNode_measurable (f : ℕ → ℕ) (U : Fields a R) (i : Index a) :
    Measurable fun z => fittedNode f U i z := by
  unfold fittedNode
  exact Complex.measurable_exp.comp (measurable_const.add
    ((measurable_const.mul (measurable_id.add (ext_measurable _))).mul measurable_const))

theorem PreparedColumn.savedSums_measurable (p : PreparedColumn a f R) (U : Fields a R) (k : ℕ) :
    Measurable fun x : Circles a => p.savedSums U x k := by
  unfold savedSums nodeSums
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun v _ =>
    ((fittedNode_measurable f U i).comp
      ((p.safe.widths.geom U).savedEntry_measurable i v)).pow_const k

theorem jac_measurable (D : Angles a) : Measurable (chart a D (rank_eq a)).jac := by
  have e : (chart a D (rank_eq a)).jac = fun z => Mollify.derivDet D.top z.1 *
      Mollify.derivDet D.later z.2 := funext fun z => D.jac_eq (rank_eq a) z.1 z.2
  rw [e]
  exact ((det_measurable D.top).comp measurable_fst).mul
    ((det_measurable D.later).comp measurable_snd)

theorem standard_root (a : Sample) :
    standard a.M = ⌊(√((col*a.n:ℕ):ℝ))^((17:ℝ)/20)⌋₊ := by
  have e : rt a.M = √((col*a.n:ℕ):ℝ) := by
    push_cast; rw [← a.S.root,Real.sqrt_sq (rt_nonneg _)]
  rw [standard,e]

/-- All contour data of one prepared column on a single torus. -/
theorem pattern_of_column {ε η m : ℝ} {C c δ : ℝ} (p : PreparedColumn a f R) (U : Fields a R)
    (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f) (one : 1 ≤ R)
    (short : (Moments.cutoff (index a.u):ℝ) * (|topTau a f| * (R+1)) ≤ 1/4)
    (d0 : 0 ≤ δ) (d1 : δ ≤ 1) (de : δ ≤ ε) (dr : 4*(rank a.row:ℝ)*δ^2 ≤ η)
    (dev : ∀ j, 0 ≤ (fittedSource a f).depth j ∧ nodeDev a f R j ≤ δ)
    (floor : ∀ i, m ≤ (a.fittedPlan.ks.get i:ℝ)) {q : Pieces a}
    (sl : Slices f (p.safe.widths.geom U).D C (p.safe.widths.geom U).L (p.safe.widths.geom U).t c
      (p.safe.widths.geom U).scales q)
    (sm : Small a (chargeConstant C)) (sm' : Small a (300*chargeConstant C))
    (pad : (p.safe.widths.geom U).PaddedBy (p.soft U) c) :
    Nonempty (Contour.CorePattern a.n a.row (rank a.row) f (N a) m ε η
      ⌊(√((col*a.n:ℕ):ℝ))^((17:ℝ)/20)⌋₊) := by
  let g := p.safe.widths.geom U
  obtain ⟨lb,small,tie⟩ := p.safe.widths.first_three U
  let D₀ := chart a g.D (rank_eq a)
  let D := Contour.Stage.compose D₀ (whole a) (whole_preserving a)
  let X := g.mass (sliceScale c g.L q)
  have hX : 0 < X := g.mass_pos (sliceScale_pos q g.L sl.scale)
  let label (x : T (rank a.row)) := p.deletedPositions U (flat a x)
  have hcell (b : Finset (Fin (rank a.row))) (J : Deleted a) (hJ : physicalDeleted a J = b) :
      {x | label x = b} = flat a ⁻¹' {y | g.deleted y = J} := by
    ext x
    constructor
    · intro h
      exact deleted_positions a _ _ (Eq.trans h hJ.symm)
    · intro (h : g.deleted (flat a x) = J)
      change physicalDeleted a (g.deleted (flat a x)) = b
      rw [h,hJ]
  have hempty : physicalDeleted a (∅ : Deleted a) = ∅ := by simp [physicalDeleted]
  have hcore : {x | label x = ∅} = whole a ⁻¹' g.core := by
    rw [hcell ∅ ∅ hempty]
    ext x
    exact g.deleted_empty (flat a x)
  obtain ⟨re,no⟩ := g.sharp_central sl sm (by norm_num : (1:ℝ) ≤ 300) sm' tie hf reg.singleton
  have emb := (whole a).measurableEmbedding
  have t₁ : (∫ x in {x | label x = ∅},
      coreDensity (D.radius x) (D.angle x) a.n a.row a.ks f (D.jac x)) =
      ∫ z in g.core, rawF a f g.D (rank_eq a) z := by
    rw [hcore]
    exact (whole_preserving a).setIntegral_preimage_emb emb (rawF a f g.D (rank_eq a)) _
  have t₂ : (∫ x in {x | label x = ∅},
      ‖coreDensity (D.radius x) (D.angle x) a.n a.row a.ks f (D.jac x)‖) =
      ∫ z in g.core, ‖rawF a f g.D (rank_eq a) z‖ := by
    rw [hcore]
    exact (whole_preserving a).setIntegral_preimage_emb emb (fun z => ‖rawF a f g.D (rank_eq a) z‖) _
  have act {k : ℕ} (hk : 1 ≤ k) (h : Contour.reduced f k ≠ 0) : k ∈ powers a f :=
    (powers_iff reg k).mpr ⟨hk,Nat.pos_of_ne_zero h⟩
  refine ⟨{
    ks := a.ks
    sum := a.len
    runs := a.runs
    D := D
    waves := fun i k => (wave_measurable g.D (rank_eq a) i k).comp (whole a).measurable
    jac := (jac_measurable g.D).comp (whole a).measurable
    label := label
    cells := ?_
    C := fun x k => ‖p.savedSums U (flat a x) k‖
    sizes := fun k => ((p.savedSums_measurable U k).comp (flat a).measurable).norm
    X := X
    pos := hX
    main := ?_
    mass := ?_
    radii := ?_
    near := ?_
    trace := ?_
    size_low := ?_
    cell := ?_ }⟩
  · intro b
    obtain ⟨J,hJ⟩ := deleted_surjective a b
    rw [hcell b J hJ]
    exact (flat a).measurable (g.deleted_measurable J)
  · rw [t₁]
    linarith only [re]
  · rw [t₂]
    linarith only [no]
  · intro x i
    exact (p.node_radius U (flat a x) i one d1 dev).trans de
  · intro x
    exact ⟨p.commonPhase U (flat a x),δ,p.phase_unit U _,d0,de,dr,
      fun i hi => p.kept_near U (flat a x) i hi d1 dev⟩
  · intro x k hk h
    exact p.physical_size U (flat a x) ⟨k,act hk h⟩ one short
  · intro x k hk h
    exact p.saved_size U (flat a x) ⟨k,act hk h⟩
  · intro F mF nF le b hb
    obtain ⟨J,hJ⟩ := deleted_surjective a b
    have jn : J ≠ ∅ := by
      rintro rfl
      exact hb (hJ.symm.trans hempty)
    let G (y : Circles a) := F ((flat a).symm y)
    have hG : ∀ y, G y ≤ p.soft U y := by
      intro y
      refine (le _).trans_eq ?_
      rw [p.soft_majorant U y hf reg,standard_root]
      change coreMajorant (p.physicalRadius U (flat a ((flat a).symm y)))
        (p.physicalAngle U (flat a ((flat a).symm y))) a.row a.ks
        ((chart a g.D (rank_eq a)).jac (pack a (flat a ((flat a).symm y)))) f
        (fun k => ‖p.savedSums U (flat a ((flat a).symm y)) k‖) _ _ = _
      rw [MeasurableEquiv.apply_symm_apply]
    obtain ⟨i₁,i₂⟩ := pad.cell sl sm lb (mF.comp (flat a).symm.measurable)
      (fun y => nF _) hG J jn
    have eF : F = G ∘ flat a := by
      funext x
      change F x = F ((flat a).symm (flat a x))
      rw [MeasurableEquiv.symm_apply_apply]
    have emb' := (flat a).measurableEmbedding
    rw [hcell b J hJ]
    constructor
    · rw [eF]
      exact ((flat_preserving a).integrableOn_comp_preimage emb').mpr i₁
    · have e : (∫ x in flat a ⁻¹' {y | g.deleted y = J}, F x) =
          ∫ y in {y | g.deleted y = J}, G y := by
        rw [eF]
        exact (flat_preserving a).setIntegral_preimage_emb emb' G _
      rw [e]
      refine i₂.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) hX.le)
      have c := price_low a J floor
      rw [← hJ,physicalDeleted_card,neg_mul]
      exact neg_le_neg c

theorem pattern_uniform {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ m q : ℕ, ∀ a : Sample, m ≤ a.M → q ≤ a.u → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → ∀ v : ℝ, (∀ i, v ≤ (a.fittedPlan.ks.get i:ℝ)) →
      Nonempty (Contour.CorePattern a.n a.row (rank a.row) f (N a) v ε η
        ⌊(√((col*a.n:ℕ):ℝ))^((17:ℝ)/20)⌋₊) := by
  have hr : (10:ℝ)^6 ≤ rad := by linarith only [rad_low]
  have one : 1 ≤ rad := by linarith only [rad_low]
  let ζ := min (min ε η) 1
  have hz : 0 < ζ := lt_min (lt_min hε hη) one_pos
  obtain ⟨C,hc,m₁,H⟩ := equation29_uniform
  obtain ⟨m₂,P⟩ := displacement_uniform rad hr
  obtain ⟨m₃,V⟩ := dev_uniform rad hr hz
  obtain ⟨m₄,T⟩ := top_short_any one (by norm_num : (0:ℝ) < 1/4)
  obtain ⟨q₁,Q₁⟩ := eventually_small (chargeConstant C) (charge_pos hc)
  obtain ⟨q₂,Q₂⟩ := eventually_small (300*chargeConstant C)
    (mul_pos (by norm_num) (charge_pos hc))
  refine ⟨m₁+m₂+m₃+m₄,q₁+q₂,?_⟩
  intro a hm hq f hf reg v floor
  obtain ⟨p,_,⟨s⟩⟩ := P a (by omega) (Bands.sharp_rank a) f hf reg
  have sm := Q₁ a (by omega)
  obtain ⟨⟨pieces,sl⟩,pad⟩ := H a (by omega) sm f hf reg p s
  obtain ⟨δ,d0,dz,dr,dev⟩ := V a (by omega) f hf reg p
  exact pattern_of_column p s.U hf reg one (T a (by omega) f hf reg) d0
    (dz.trans (min_le_right _ _)) (dz.trans ((min_le_left _ _).trans (min_le_left _ _)))
    (dr.trans ((min_le_left _ _).trans (min_le_right _ _))) dev floor sl sm (Q₂ a (by omega)) pad

end Contour.Torus.Iterated.Fitted.Outside
