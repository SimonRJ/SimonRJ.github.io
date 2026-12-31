import Hopkins.Contour.PatternCells
import Hopkins.Contour.PatternStatement
import Contour.QuantAngularSparse
import Contour.QuantRateEdgesQuiet
import Contour.TopShort

/-! Positions and power sums of the physical nodes, uniformly in the
column. Exceptional nodes are allowed at every angle. -/
noncomputable section
variable [Contour.Tilt.Setup]
open MeasureTheory Finset UnitAddTorus Real Metric
namespace Contour.Torus.Iterated.Fitted.Outside
open OPAC038 OPAC038.Torus OPAC038.Torus.Iterated OPAC038.Torus.Iterated.Fitted OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

/-- The largest deviation of a node in block j from the centre. -/
def nodeDev (a : Sample) (f : ℕ → ℕ) (R : ℝ) (j : Index a) : ℝ :=
  2*((fittedSource a f).depth j + 2*R*(fittedSource a f).width j)

theorem fitted_near (w : Widths a f R) (U : Fields a R) (i : Index a) {z : ℂ} (hz : ‖z‖ ≤ R)
    (d0 : 0 ≤ (fittedSource a f).depth i) (small : nodeDev a f R i ≤ 1) :
    ‖fittedNode f U i z - 1‖ ≤ nodeDev a f R i := by
  have hp := w.rad_pos.trans_le (w.rad_le i)
  have b : ‖z + Coupled.ext (U.u i) z‖ ≤ 2*R := by
    refine (norm_add_le _ _).trans ?_
    linarith only [hz,w.one,(Coupled.ext_norm (U.u i) z).trans
      ((norm_le_pi_norm U.u i).trans U.bound)]
  have h : ‖(-((fittedSource a f).depth i : ℂ) +
      (((fittedSource a f).width i : ℂ) * (z + Coupled.ext (U.u i) z)) * Complex.I)‖ ≤
      (fittedSource a f).depth i + 2*R*(fittedSource a f).width i := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_neg,Complex.norm_real,Real.norm_of_nonneg d0]
    · rw [norm_mul,Complex.norm_I,mul_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le,
        mul_comm (2*R)]
      exact mul_le_mul_of_nonneg_left b hp.le
  unfold nodeDev at small ⊢
  rw [fittedNode]
  refine (Complex.norm_exp_sub_one_le (h.trans (by linarith only [small,norm_nonneg (z)]))).trans ?_
  exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem dev_uniform (R : ℝ) (hR : 10^6 ≤ R) {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → PreparedColumn a f R →
      ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ ε ∧ 4*(rank a.row:ℝ)*δ^2 ≤ ε ∧
        ∀ j, 0 ≤ (fittedSource a f).depth j ∧ nodeDev a f R j ≤ δ := by
  let K := 4+4*R*4000
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨m,hm⟩ := exists_nat_gt ((K/ε)^3 + (4*K^2/ε)^12 + 1)
  refine ⟨m,?_⟩
  intro a am f hf reg p
  let q := (rt a.M)^((1:ℝ)/3)
  have mb : (m:ℝ) ≤ rt a.M := rt_le am
  have t1 : 0 ≤ (K/ε)^3 := by positivity
  have t2 : 0 ≤ (4*K^2/ε)^12 := by positivity
  have r1 : 1 ≤ rt a.M := by linarith only [mb,hm,t1,t2]
  have r0 : 0 < rt a.M := by linarith only [r1]
  have q0 : 0 < q := rpow_pos_of_pos r0 _
  have q3 : q^3 = rt a.M := by
    unfold q
    rw [← rpow_natCast,← rpow_mul r0.le]
    norm_num
  have q1 : 1 ≤ q := one_le_rpow r1 (by norm_num)
  have qr : q ≤ rt a.M := by rw [← q3]; exact le_self_pow₀ q1 (by decide)
  have big : K/ε ≤ q := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) q0.le
    rw [q3]; linarith only [mb,hm,t2]
  refine ⟨K/q,by positivity,?_,?_,?_⟩
  · rw [div_le_iff₀ q0]; rwa [div_le_iff₀ he,mul_comm] at big
  · have rk : (rank a.row:ℝ)^2 ≤ q^3 := by
      rw [q3]
      exact (Bands.sharp_rank a).real.trans (by linarith only [r0])
    have s : 4*K^2/ε*(rank a.row:ℝ) ≤ q^2 := by
      have h12 : (4*K^2/ε)^4 ≤ q := by
        apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) q0.le
        rw [q3,← pow_mul]; linarith only [mb,hm,t1]
      apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
      calc
        _ = (4*K^2/ε)^4*((rank a.row:ℝ)^2)^2 := by ring
        _ ≤ q*(q^3)^2 := mul_le_mul h12 (pow_le_pow_left₀ (sq_nonneg _) rk 2) (by positivity) q0.le
        _ ≤ q*(q^3)^2*q := le_mul_of_one_le_right (by positivity) q1
        _ = _ := by ring
    rw [div_pow,mul_div_assoc',div_le_iff₀ (by positivity)]
    rw [div_mul_eq_mul_div,div_le_iff₀ he] at s
    linarith only [s]
  · intro j
    change Fin (a.tail.length+1) at j
    induction j using Fin.cases with
    | zero =>
      refine ⟨le_rfl,?_⟩
      have tw : (fittedSource a f).width (first a) ≤ 4000/q := by
        change 2*π*topTurns a f ≤ _
        have t := (topTurns_bounds hf reg).2.2
        have u : 512/rt a.M ≤ 512/q := div_le_div_of_nonneg_left (by norm_num) q0 qr
        have v := mul_le_mul_of_nonneg_left (t.trans u) (by positivity : 0 ≤ 2*π)
        refine v.trans ?_
        rw [mul_div_assoc',div_le_div_iff_of_pos_right q0]
        linarith only [pi_lt_d2]
      change 2*((0:ℝ) + 2*R*(fittedSource a f).width (first a)) ≤ K/q
      have hr : 0 ≤ 4*R := by linarith only [hR]
      have x := mul_le_mul_of_nonneg_left tw hr
      have y : 4*R*(4000/q) ≤ K/q := by
        rw [mul_div_assoc',div_le_div_iff_of_pos_right q0]
        unfold K; linarith only
      linarith only [x,y]
    | succ i =>
      rw [nodeDev,depth_later]
      have ps := later_pos a i
      refine ⟨ps.le,?_⟩
      have l := (laterDepth_scale a i).2
      have w := p.domain.later i.succ (Fin.succ_ne_zero i)
      rw [depth_later] at w
      have wp := p.safe.widths.rad_pos.trans_le (p.safe.widths.rad_le i.succ)
      have x : 2*R*(fittedSource a f).width i.succ ≤ laterDepth a i := by
        have : 0 ≤ R*(fittedSource a f).width i.succ := mul_nonneg (by linarith only [hR]) wp.le
        linarith only [w,ps,this,wp]
      have y : 4*laterDepth a i ≤ K/q := by
        refine (mul_le_mul_of_nonneg_left l (by norm_num)).trans ?_
        rw [← div_eq_mul_inv]
        apply div_le_div_of_nonneg_right _ q0.le
        unfold K; nlinarith only [hR]
      linarith only [x,y]

namespace PreparedColumn
variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

theorem kept_near (k : Fin (WindowLaw.rank a.row)) (hk : k ∉ p.deletedPositions U x) {δ : ℝ}
    (hd : δ ≤ 1) (h : ∀ j, 0 ≤ (fittedSource a f).depth j ∧ nodeDev a f R j ≤ δ) :
    ‖p.physicalNode U x k - p.commonPhase U x‖ ≤ δ := by
  have e := p.physical_kept U x k hk
  rw [saved_node,savedPhysicalNode] at e
  change p.physicalNode U x k = _ at e
  let q := physicalLabel a k
  rw [e,← mul_sub_one,norm_mul,phase_unit,one_mul]
  exact (fitted_near p.safe.widths U q.1 ((p.safe.widths.geom U).saved_bound x q.1 q.2)
    (h q.1).1 ((h q.1).2.trans hd)).trans (h q.1).2

/-- All radii are close to one, for kept and exceptional labels. -/
theorem exponent_size (j : Index a) (v : Fin (width a j)) (one : 1 ≤ R)
    (d0 : 0 ≤ (fittedSource a f).depth j) :
    |p.exponentAt U x j v| ≤ nodeDev a f R j/2 := by
  have hp := p.safe.widths.rad_pos.trans_le (p.safe.widths.rad_le j)
  have s := (Complex.abs_im_le_norm _).trans (p.shiftAt_bound U x j v)
  have e : 2*π*(turnsAt a f j/4) = (fittedSource a f).width j/4 := by
    change _ = 2*π*turnsAt a f j/4
    ring
  unfold exponentAt nodeDev
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg d0,abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
  have t := (mul_le_mul_of_nonneg_left s (by positivity : 0 ≤ 2*π)).trans_eq e
  have u := mul_le_mul_of_nonneg_right one hp.le
  linarith only [t,u,hp]

theorem node_radius (k : Fin (WindowLaw.rank a.row)) (one : 1 ≤ R) {δ : ℝ}
    (hd : δ ≤ 1) (h : ∀ j, 0 ≤ (fittedSource a f).depth j ∧ nodeDev a f R j ≤ δ) :
    |‖p.physicalNode U x k‖ - 1| ≤ δ := by
  rw [physicalNode_norm]
  let q := physicalLabel a k
  have b := p.exponent_size U x q.1 (Fin.cast (width_eq a q.1).symm q.2) one (h q.1).1
  have c : |-(p.labelExponent U x q)| ≤ δ/2 := by
    rw [abs_neg]
    exact b.trans (by linarith only [(h q.1).2])
  refine (Real.abs_exp_sub_one_le (c.trans (by linarith only [hd]))).trans ?_
  linarith only [c]

/-- A node raised to an active power is at most three halves. -/
theorem node_power (k : Fin (WindowLaw.rank a.row)) (s : ↥(powers a f)) (one : 1 ≤ R)
    (short : (Moments.cutoff (index a.u):ℝ) * (|topTau a f| * (R+1)) ≤ 1/4) :
    ‖p.physicalNode U x k ^ s.val‖ ≤ 3/2 ∧ ‖p.savedPhysicalNode U x k ^ s.val‖ ≤ 3/2 := by
  have cut : (s.val:ℝ) ≤ Moments.cutoff (index a.u) := by
    have h := (mem_Icc.mp (mem_filter.mp s.property).1).2
    exact_mod_cast h
  have e4 : exp (1/4:ℝ) ≤ 3/2 := by
    have h := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
    exact h.trans (by norm_num)
  -- an exponent bounded below by the first width suffices
  have key {t : ℝ} (ht : -((fittedSource a f).width (first a)*(R+1)) ≤ t) :
      exp (-t)^s.val ≤ 3/2 := by
    rw [← Real.exp_nat_mul]
    refine (Real.exp_le_exp.mpr ?_).trans e4
    refine le_trans ?_ short
    rw [width_first] at ht
    have u : -t ≤ |topTau a f| * (R+1) :=
      (neg_le.mp ht).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith only [one]))
    exact (mul_le_mul_of_nonneg_left u (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right cut (mul_nonneg (abs_nonneg _) (by linarith only [one])))
  let q := physicalLabel a k
  have low (j : Index a) {c : ℝ} (hc : |c| ≤ (fittedSource a f).width j*(R+1)) :
      -((fittedSource a f).width (first a)*(R+1)) ≤ (fittedSource a f).depth j + c := by
    have c' := (abs_le.mp hc).1
    have w1 : 0 ≤ (fittedSource a f).width (first a)*(R+1) :=
      mul_nonneg p.safe.widths.rad_pos.le (by linarith only [one])
    by_cases hj : j = first a
    · subst hj
      have : (fittedSource a f).depth (first a) = 0 := rfl
      linarith only [c',this]
    · have l := p.domain.later j hj
      have wp := p.safe.widths.rad_pos.trans_le (p.safe.widths.rad_le j)
      have d0 : 0 ≤ (fittedSource a f).depth j := by nlinarith only [l,wp,one]
      have v : (fittedSource a f).width j*(R+1) ≤ (fittedSource a f).width j*(16*(4*R)+1) :=
        mul_le_mul_of_nonneg_left (by linarith only [one]) wp.le
      linarith only [c',v,l,d0,w1]
  constructor
  · rw [norm_pow,physicalNode_norm]
    apply key
    apply low q.1
    have sb := (Complex.abs_im_le_norm _).trans
      (p.shiftAt_bound U x q.1 (Fin.cast (width_eq a q.1).symm q.2))
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
    have wp := p.safe.widths.rad_pos.trans_le (p.safe.widths.rad_le q.1)
    have t := mul_le_mul_of_nonneg_left sb (by positivity : 0 ≤ 2*π)
    have e : 2*π*(turnsAt a f q.1/4) = (fittedSource a f).width q.1/4 := by
      change _ = 2*π*turnsAt a f q.1/4
      ring
    refine (t.trans_eq e).trans ?_
    nlinarith only [wp,one]
  · let z := (p.safe.widths.geom U).savedEntry x q.1 q.2
    have hz : ‖z‖ ≤ R := (p.safe.widths.geom U).saved_bound x q.1 q.2
    have wp := p.safe.widths.rad_pos.trans_le (p.safe.widths.rad_le q.1)
    have b : ‖z + Coupled.ext (U.u q.1) z‖ ≤ R+1 := by
      refine (norm_add_le _ _).trans ?_
      linarith only [hz,(Coupled.ext_norm (U.u q.1) z).trans
        ((norm_le_pi_norm U.u q.1).trans U.bound)]
    have n : ‖p.savedPhysicalNode U x k‖ = exp (-((fittedSource a f).depth q.1 +
        (fittedSource a f).width q.1 * (z + Coupled.ext (U.u q.1) z).im)) := by
      change ‖p.commonPhase U x * fittedNode f U q.1 z‖ = _
      rw [norm_mul,phase_unit,one_mul,fittedNode,Complex.norm_exp]
      congr 1
      simp only [Complex.add_re,Complex.neg_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
        Complex.mul_im,Complex.ofReal_im,Complex.I_im]
      ring
    rw [norm_pow,n]
    apply key
    apply low q.1
    rw [abs_mul,abs_of_pos wp]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans b) wp.le

theorem saved_size (s : ↥(powers a f)) : (N a:ℝ)/2 ≤ ‖p.savedSums U x s.val‖ := by
  have b := physical_trace_bound s U _ ((p.safe.widths.geom U).saved_bound x) (p.cost s)
  have al : (N a:ℝ) ≤ (fittedSource a f).aligned s := (fittedSource a f).aligned_top s rfl
  have ap := physical_aligned_pos s
  have t := (norm_sub_norm_le (1:ℂ) _).trans ((norm_sub_rev _ _).trans_le b)
  change _ - ‖p.savedSums U x s.val / _‖ ≤ _ at t
  rw [norm_one,norm_div,Complex.norm_real,Real.norm_of_nonneg ap.le] at t
  have u : 99/100 ≤ ‖p.savedSums U x s.val‖/(fittedSource a f).aligned s := by linarith only [t]
  rw [le_div_iff₀ ap] at u
  linarith only [u,al,ap]

theorem physical_size (s : ↥(powers a f)) (one : 1 ≤ R)
    (short : (Moments.cutoff (index a.u):ℝ) * (|topTau a f| * (R+1)) ≤ 1/4) :
    (N a:ℝ)/2 ≤ ‖Torus.S (p.physicalRadius U x) (s.val:ℕ) (p.physicalAngle U x)‖ +
      3*(p.deletedPositions U x).card := by
  have low := p.saved_size U x s
  rw [← p.saved_power_norm U x] at low
  have e : Pairs.power (p.savedRadius U x) (0 : T (WindowLaw.rank a.row)) s.val =
      ∑ k, p.savedPhysicalNode U x k ^ s.val := by
    rw [Pairs.power,Spread.sum_form]
    simp only [Damping.natural_wave,saved_node]
  have e' : Torus.S (p.physicalRadius U x) (s.val:ℕ) (p.physicalAngle U x) =
      ∑ k, p.physicalNode U x k ^ s.val := by
    rw [Spread.sum_form]
    simp only [Damping.natural_wave]
    rfl
  have d : ‖(∑ k, p.savedPhysicalNode U x k ^ s.val) - ∑ k, p.physicalNode U x k ^ s.val‖ ≤
      3*(p.deletedPositions U x).card := by
    rw [← sum_sub_distrib,← sum_subset (subset_univ (p.deletedPositions U x))]
    · refine (norm_sum_le_of_le _ (fun k _ => (norm_sub_le _ _).trans
        (add_le_add (p.node_power U x k s one short).2 (p.node_power U x k s one short).1))).trans_eq ?_
      rw [sum_const,nsmul_eq_mul]
      ring
    · intro k _ hk
      have h := p.physical_kept U x k hk
      rw [saved_node] at h
      change p.physicalNode U x k = _ at h
      rw [h,sub_self]
  rw [e] at low
  rw [e']
  have t := norm_sub_norm_le (∑ k, p.savedPhysicalNode U x k ^ s.val) (∑ k, p.physicalNode U x k ^ s.val)
  linarith only [low,d,t]

theorem soft_majorant (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f) :
    p.soft U x = coreMajorant (p.physicalRadius U x) (p.physicalAngle U x) a.row a.ks
      ((chart a (p.safe.widths.geom U).D (rank_eq a)).jac (pack a x)) f
      (fun k => ‖p.savedSums U x k‖) (standard a.M) a.n := by
  have h := (p.physical_split U x).band_eq (index a.u) (standard a.M) f
  rw [soft,← h]
  unfold coreMajorant outside Bands.outsidePart
  congr 1
  have low := Bands.cutoff_pos a
  have zero : ∀ k, a.n < k ∨ Moments.cutoff (index a.u) < k → f k = 0 := by
    rintro k (h|h)
    · exact hf.2.1 k h
    · exact Moments.outside reg.estimates k h
  let A (k : ℕ) := ‖Torus.S (p.physicalRadius U x) (k:ℕ) (p.physicalAngle U x)‖
  let W := max (a.n+1) (Moments.cutoff (index a.u)+1)
  have l : (∏ k ∈ Outlier.band (index a.u) (standard a.M), A k ^ f k) =
      ∏ k ∈ Ico (standard a.M+1) W, A k ^ f k := by
    refine prod_subset ?_ ?_
    · intro k hk
      simp only [Outlier.band,mem_Ico] at *
      omega
    · intro k hk hn
      simp only [Outlier.band,mem_Ico] at *
      rw [zero k (.inr (by omega)),pow_zero]
  have r : (∏ k ∈ Ico (standard a.M+1) (a.n+1), A k ^ reduced f k) =
      ∏ k ∈ Ico (standard a.M+1) W, A k ^ f k := by
    have : (∏ k ∈ Ico (standard a.M+1) (a.n+1), A k ^ reduced f k) =
        ∏ k ∈ Ico (standard a.M+1) (a.n+1), A k ^ f k := by
      refine prod_congr rfl fun k hk => ?_
      rw [mem_Ico] at hk
      rw [reduced,if_neg (by omega)]
    rw [this]
    refine prod_subset ?_ ?_
    · intro k hk
      simp only [mem_Ico] at *
      omega
    · intro k hk hn
      simp only [mem_Ico] at *
      rw [zero k (.inl (by omega)),pow_zero]
  exact l.trans r.symm

end PreparedColumn
end Contour.Torus.Iterated.Fitted.Outside
