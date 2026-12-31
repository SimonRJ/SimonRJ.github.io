import Hopkins.ScaleLink
import Hopkins.SaddleTargets
import Mathlib.Tactic.FinCases

/-!
# Tail coupling of the two- and six-row clusters

All eight coordinates occur in the square of the power sum. The uniform
convergence argument keeps the mixed terms. At balanced assignments
the real part of the exponential of the correction is positive. The
remaining cross product is positive by separation of the two ratios.
-/
noncomputable section
namespace Hopkins
open Filter Topology
open scoped ComplexConjugate

/-- The zero index will have coefficient zero, including in the limit. -/
def couplingKernel (k : ℕ) (w : Fin 8 → ℂ) : ℂ :=
  -(1/2 : ℂ) * (∑ i, w i ^ k) ^ 2

def coupling (a : ℕ → ℝ) (w : Fin 8 → ℂ) : ℂ :=
  ∑' k, (a k : ℂ) * couplingKernel k w

def columnCouplingCoeff (f : ℕ → ℕ) (r : ℝ) (k : ℕ) : ℝ :=
  columnCoeff f r k + 1 / k

def limitCouplingCoeff (x : ℕ → ℝ) (γ : ℝ) (k : ℕ) : ℝ :=
  limitCoeff x γ k + 1 / k

theorem columnCouplingCoeff_eq (f : ℕ → ℕ) (r : ℝ) (k : ℕ) :
    columnCouplingCoeff f r k = if k = 0 then 0 else (f k : ℝ) / r ^ 2 := by
  by_cases hk : k = 0 <;> simp [columnCouplingCoeff, columnCoeff, hk]

theorem limitCouplingCoeff_eq (x : ℕ → ℝ) (γ : ℝ) (k : ℕ) :
    limitCouplingCoeff x γ k = x k / (γ * k) := by
  by_cases hk : k = 0
  · simp [limitCouplingCoeff, limitCoeff, hk]
  rw [limitCouplingCoeff, limitCoeff, if_neg hk, sub_div, sub_add_cancel, div_div]

def columnCoupling (f : ℕ → ℕ) (r : ℝ) := coupling (columnCouplingCoeff f r)
def limitCoupling (x : ℕ → ℝ) (γ : ℝ) := coupling (limitCouplingCoeff x γ)

theorem couplingKernel_bound {ρ : ℝ} {w : Fin 8 → ℂ} (hw : ∀ j, ‖w j‖ ≤ ρ)
    (k : ℕ) : ‖couplingKernel k w‖ ≤ 32 * (ρ ^ 2) ^ k := by
  have hsum : ‖∑ i, w i ^ k‖ ≤ 8 * ρ ^ k := by
    refine (norm_sum_le _ _).trans ?_
    have h := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin 8) _ =>
      show ‖w i ^ k‖ ≤ ρ ^ k by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hw i) k)
    simpa using h
  rw [couplingKernel, norm_mul, norm_neg, norm_div, norm_one, norm_pow]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hsum 2)
    (by positivity)).trans_eq ?_
  rw [show ‖(2:ℂ)‖ = 2 by norm_num, ← pow_mul, mul_comm 2 k, pow_mul]
  ring

private theorem couplingCoeff_bound {a : ℕ → ℝ} {B : ℝ} (ha : ∀ k, ‖a k‖ ≤ B) (k : ℕ) :
    ‖a k + 1/(k : ℝ)‖ ≤ B + 1 := by
  refine (norm_add_le _ _).trans (add_le_add (ha k) ?_)
  by_cases hk : k = 0
  · simp [hk]
  rw [Real.norm_of_nonneg (by positivity)]
  simpa only [div_one] using one_div_le_one_div_of_le zero_lt_one
    (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hk) : 1 ≤ (k : ℝ))

private theorem coupling_majorant {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun k : ℕ => 32 * (ρ ^ 2) ^ k) :=
  (summable_geometric_of_lt_one (sq_nonneg ρ) (by nlinarith)).mul_left 32

private theorem coupling_sum_bound {a : ℕ → ℝ} {B ρ : ℝ}
    (ha : ∀ k, ‖a k‖ ≤ B) {w : Fin 8 → ℂ} (hw : ∀ j, ‖w j‖ ≤ ρ) (k : ℕ) :
    ‖(a k : ℂ) * couplingKernel k w‖ ≤ B * (32 * (ρ ^ 2) ^ k) := by
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul (ha k) (couplingKernel_bound hw k) (norm_nonneg _)
    ((norm_nonneg _).trans (ha k))

theorem coupling_summable {a : ℕ → ℝ} {B ρ : ℝ}
    (ha : ∀ k, ‖a k‖ ≤ B) {w : Fin 8 → ℂ} (hw : ∀ j, ‖w j‖ ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun k => (a k : ℂ) * couplingKernel k w) :=
  ((coupling_majorant ((norm_nonneg _).trans (hw 0)) hρ1).mul_left B).of_norm_bounded _
    (coupling_sum_bound ha hw)

variable {s x r : ℕ → ℝ} {m : ℕ → ℕ} {f : ℕ → ℕ → ℕ} {γ : ℝ}

/-- Uniform convergence of the logarithmic coupling on each closed polydisk. -/
theorem coupling_limit_disk (hf : ProfileLimit s x m f) (hγ : 0 < γ)
    (hr : Tendsto (fun i => r i ^ 2 / s (m i)) atTop (𝓝 γ))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) :
    TendstoUniformlyOn (fun i => columnCoupling (f i) (r i)) (limitCoupling x γ)
      atTop {w : Fin 8 → ℂ | ∀ j, ‖w j‖ ≤ ρ} := by
  obtain ⟨B,hb,hb'⟩ := phase_coefficient_bound hf hγ hr
  let D (i k : ℕ) := ‖limitCoeff x γ k - columnCoeff (f i) (r i) k‖ * (32 * (ρ^2)^k)
  have hD (k : ℕ) : Tendsto (fun i => D i k) atTop (𝓝 0) := by
    simpa [D] using ((phase_coefficient_limit hf hγ hr k).const_sub
      (limitCoeff x γ k)).norm.mul_const (32 * (ρ ^ 2)^k)
  have hD' : ∀ᶠ i in atTop, ∀ k, ‖D i k‖ ≤ (B+B) * (32 * (ρ^2)^k) := by
    filter_upwards [hb'] with i hi k
    unfold D
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add (hb k) (hi k)))
      (by positivity)
  have ht := tendsto_tsum_of_dominated_convergence (f := D) (g := fun _ => 0)
    ((coupling_majorant hρ hρ1).mul_left (B + B)) hD hD'
  rw [tsum_zero] at ht
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [ht.eventually_lt_const hε, hD', hb'] with i hi hd hi' w hw
  have hm := coupling_summable (couplingCoeff_bound hb) hw hρ1
  have hn := coupling_summable (couplingCoeff_bound hi') hw hρ1
  unfold limitCoupling columnCoupling coupling limitCouplingCoeff columnCouplingCoeff
  rw [dist_eq_norm, ← hm.tsum_sub hn]
  apply lt_of_le_of_lt _ hi
  apply tsum_of_norm_bounded
    ((((coupling_majorant hρ hρ1).mul_left (B+B)).of_norm_bounded _ hd).hasSum)
  intro k
  rw [← sub_mul, ← Complex.ofReal_sub, add_sub_add_right_eq_sub, norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_left (couplingKernel_bound hw k) (norm_nonneg _)

/-- The same limit holds when all eight coordinates move. -/
theorem coupling_limit_moving (hf : ProfileLimit s x m f) (hγ : 0 < γ)
    (hr : Tendsto (fun i => r i ^ 2 / s (m i)) atTop (𝓝 γ))
    {w : ℕ → Fin 8 → ℂ} {v : Fin 8 → ℂ} (hw : ∀ j, Tendsto (fun i => w i j) atTop (𝓝 (v j)))
    (hv : ∀ j, ‖v j‖ < 1) :
    Tendsto (fun i => columnCoupling (f i) (r i) (w i)) atTop (𝓝 (limitCoupling x γ v)) := by
  obtain ⟨B,_,hb⟩ := phase_coefficient_bound hf hγ hr
  obtain ⟨k,_,hmax⟩ := Finset.exists_max_image Finset.univ (fun j => ‖v j‖) Finset.univ_nonempty
  obtain ⟨ρ,hρ,hρ1⟩ := exists_between (hv k)
  have hlate : ∀ᶠ i in atTop, ∀ j, ‖w i j‖ ≤ ρ := by
    apply eventually_all.mpr
    intro j
    exact ((hw j).norm.eventually_lt_const
      ((hmax j (Finset.mem_univ j)).trans_lt hρ)).mono fun _ h => h.le
  unfold columnCoupling limitCoupling coupling
  apply tendsto_tsum_of_dominated_convergence
    ((coupling_majorant ((norm_nonneg _).trans hρ.le) hρ1).mul_left (B+1))
  · intro l
    have hc := (phase_coefficient_limit hf hγ hr l).add_const (1 / (l : ℝ))
    apply (Complex.continuous_ofReal.continuousAt.tendsto.comp hc).mul
    apply Tendsto.const_mul
    apply Tendsto.pow
    exact tendsto_finset_sum _ fun j _ => (hw j).pow l
  · filter_upwards [hb,hlate] with i hi hi' l
    exact coupling_sum_bound (couplingCoeff_bound hi) hi' l

/-- The scale is the actual number of core rows, after deleting the singleton. -/
theorem paper_coupling_limit [Palette] (q : ℕ) (hq : 1 ≤ q) (L : ℕ) (hL : 3 ≤ L)
    (j : ℕ) (hj : 2 ≤ j) (hm : StrictMono m)
    (hf : ProfileLimit (stretch OPAC038.Limit.alpha) x m f)
    {w : ℕ → Fin 8 → ℂ} {v : Fin 8 → ℂ} (hw : ∀ k, Tendsto (fun i => w i k) atTop (𝓝 (v k)))
    (hv : ∀ k, ‖v k‖ < 1) :
    Tendsto (fun i => columnCoupling (f i) (paperRank q L j (m i) : ℝ) (w i))
      atTop (𝓝 (limitCoupling x (1-1/(j : ℝ)) v)) := by
  have hp : (1 : ℝ) < j := Nat.one_lt_cast.mpr hj
  exact coupling_limit_moving (r := fun i => (paperRank q L j (m i) : ℝ)) hf
    (sub_pos.mpr ((div_lt_one (zero_lt_one.trans hp)).mpr hp))
    ((paper_layout_scale q hq L hL j hj).comp hm.tendsto_atTop) hw hv

def pairNodes (z : ℂ) : Fin 2 → ℂ := ![z,conj z]
def triplePairNodes (w : ℂ) : Fin 6 → ℂ := ![w,conj w,w,conj w,w,conj w]
def balancedNodes (z w : ℂ) : Fin 8 → ℂ := ![z,conj z,w,conj w,w,conj w,w,conj w]

theorem balanced_power_sum (z w : ℂ) (k : ℕ) :
    (∑ i, balancedNodes z w i ^ k) =
    z ^ k + conj z ^ k + 3 * (w ^ k + conj w ^ k) := by
  simp [balancedNodes, Fin.sum_univ_succ]
  ring

/-- No assumption on the relative phases is needed for the coupling to be real. -/
theorem balanced_coupling_real (a : ℕ → ℝ) (z w : ℂ) :
    conj (coupling a (balancedNodes z w)) = coupling a (balancedNodes z w) := by
  unfold coupling
  rw [Complex.conj_tsum]
  refine tsum_congr fun k => ?_
  have hsum : conj (∑ i, balancedNodes z w i ^ k) = ∑ i, balancedNodes z w i ^ k := by
    rw [balanced_power_sum]
    simp only [map_mul, map_pow, map_add, map_ofNat, starRingEnd_apply, star_star]
    ring
  simp only [couplingKernel, map_mul, map_pow, hsum, map_neg, map_div₀,
    map_one, Complex.conj_ofReal, map_ofNat]

theorem balanced_exp_pos (a : ℕ → ℝ) (z w : ℂ) :
    ∃ c : ℝ, 0 < c ∧ Complex.exp (coupling a (balancedNodes z w)) = (c : ℂ) := by
  obtain ⟨t,ht⟩ := Complex.conj_eq_iff_real.mp (balanced_coupling_real a z w)
  exact ⟨Real.exp t, Real.exp_pos t, by rw [ht,Complex.ofReal_exp]⟩

def clusterCross (z : Fin 2 → ℂ) (w : Fin 6 → ℂ) : ℂ :=
  ∏ i, ∏ j, (1 - w j / z i)

theorem balanced_cross_factor (z w : ℂ) :
    clusterCross (pairNodes z) (triplePairNodes w) =
      ((Complex.normSq (1-w/z) * Complex.normSq (1-conj w/z)) ^ 3 : ℝ) := by
  rw [Complex.ofReal_pow, Complex.ofReal_mul, ← Complex.mul_conj, ← Complex.mul_conj]
  simp [clusterCross, pairNodes, triplePairNodes, Fin.prod_univ_succ]
  ring

theorem balanced_cross_pos {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) (hne : z ≠ w) :
    ∃ c : ℝ, 0 < c ∧ clusterCross (pairNodes z) (triplePairNodes w) = (c : ℂ) := by
  have hz' : z ≠ 0 := by
    rintro rfl
    simp at hz
  have hne' : conj w ≠ z := by
    intro he
    have e := congrArg Complex.im he
    rw [Complex.conj_im] at e
    linarith
  have hpos (u : ℂ) (hu : u ≠ z) : 0 < Complex.normSq (1-u/z) :=
    Complex.normSq_pos.mpr (sub_ne_zero.mpr (Ne.symm fun he => hu ((div_eq_one_iff_eq hz').mp he)))
  exact ⟨_, pow_pos (mul_pos (hpos _ hne.symm) (hpos _ hne')) 3, balanced_cross_factor z w⟩

theorem balanced_cross_limit {z w : ℕ → ℂ} {a b : ℂ} (hz : Tendsto z atTop (𝓝 a))
    (hw : Tendsto w atTop (𝓝 b)) (ha : 0 < a.im) :
    Tendsto (fun i => clusterCross (pairNodes (z i)) (triplePairNodes (w i))) atTop
      (𝓝 (clusterCross (pairNodes a) (triplePairNodes b))) := by
  have ha' : a ≠ 0 := by
    rintro rfl
    simp at ha
  have hz' : ∀ j, Tendsto (fun i => pairNodes (z i) j) atTop (𝓝 (pairNodes a j)) := by
    intro j
    fin_cases j
    · exact hz
    · exact (Complex.continuous_conj.tendsto a).comp hz
  have hw' : ∀ j, Tendsto (fun i => triplePairNodes (w i) j) atTop (𝓝 (triplePairNodes b j)) := by
    intro j
    fin_cases j <;> first | exact hw | exact (Complex.continuous_conj.tendsto b).comp hw
  have hna (j) : pairNodes a j ≠ 0 := by
    fin_cases j <;> simp [pairNodes, ha']
  unfold clusterCross
  exact tendsto_finset_prod _ fun j _ => tendsto_finset_prod _ fun k _ =>
    ((hw' k).div (hz' j) (hna j)).const_sub 1

theorem balanced_nodes_limit {z w : ℕ → ℂ} {a b : ℂ} (hz : Tendsto z atTop (𝓝 a))
    (hw : Tendsto w atTop (𝓝 b)) (j : Fin 8) :
    Tendsto (fun i => balancedNodes (z i) (w i) j) atTop (𝓝 (balancedNodes a b j)) := by
  fin_cases j <;> first
    | exact hz
    | exact (Complex.continuous_conj.tendsto a).comp hz
    | exact hw
    | exact (Complex.continuous_conj.tendsto b).comp hw

theorem balanced_nodes_disk {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (j : Fin 8) :
    ‖balancedNodes a b j‖ < 1 := by
  fin_cases j <;> simp [balancedNodes, ha, hb]

/-- The interaction of the two separate clusters at balanced nodes. -/
def balancedInteraction (A : ℕ → ℝ) (z w : ℂ) : ℂ :=
  clusterCross (pairNodes z) (triplePairNodes w) * Complex.exp (coupling A (balancedNodes z w))

theorem balanced_interaction_pos (A : ℕ → ℝ) {z w : ℂ}
    (hz : 0 < z.im) (hw : 0 < w.im) (hne : z ≠ w) :
    ∃ c : ℝ, 0 < c ∧ balancedInteraction A z w = (c : ℂ) := by
  obtain ⟨a,ha,ha'⟩ := balanced_cross_pos hz hw hne
  obtain ⟨b,hb,hb'⟩ := balanced_exp_pos A z w
  exact ⟨a*b,mul_pos ha hb,by rw [balancedInteraction, ha', hb', Complex.ofReal_mul]⟩

/-- With the two distinct ratios of the actual rows, the limiting critical
equations exclude shared saddle points. -/
theorem cluster_saddles_distinct {q j : ℕ} (hj : 2 ≤ j) {z w : ℂ} {g : ℂ → ℂ}
    (hz : z * deriv g z = ((q + 1/(j:ℝ) : ℝ) : ℂ))
    (hw : w * deriv g w = (q : ℂ)) : z ≠ w := by
  rintro rfl
  have he := congrArg Complex.re (hz.symm.trans hw)
  simp only [Complex.ofReal_re, Complex.natCast_re] at he
  exact (lt_add_of_pos_right (q : ℝ) (by positivity : (0:ℝ) < 1/(j:ℝ))).ne' he

theorem paper_interaction_limit [Palette] (q : ℕ) (hq : 1 ≤ q) (L : ℕ) (hL : 3 ≤ L)
    (j : ℕ) (hj : 2 ≤ j) (hm : StrictMono m)
    (hf : ProfileLimit (stretch OPAC038.Limit.alpha) x m f)
    {z w : ℕ → ℂ} {a b : ℂ} (hz : Tendsto z atTop (𝓝 a)) (hw : Tendsto w atTop (𝓝 b))
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hai : 0 < a.im) :
    Tendsto (fun i => balancedInteraction (columnCouplingCoeff (f i)
      (paperRank q L j (m i) : ℝ)) (z i) (w i)) atTop
      (𝓝 (balancedInteraction (limitCouplingCoeff x (1 - 1/(j:ℝ))) a b)) := by
  have hc := paper_coupling_limit q hq L hL j hj hm hf
    (w := fun i => balancedNodes (z i) (w i)) (v := balancedNodes a b)
    (balanced_nodes_limit hz hw) (balanced_nodes_disk ha hb)
  exact (balanced_cross_limit hz hw hai).mul (Complex.continuous_exp.continuousAt.tendsto.comp hc)

/-- The positive limit and its explicit value concern the actual rank
sequence. Only the existence and convergence of the saddles are inputs. -/
theorem paper_interaction_positive_limit [Palette] (q : ℕ) (hq : 1 ≤ q) (L : ℕ) (hL : 3 ≤ L)
    (j : ℕ) (hj : 2 ≤ j) (hm : StrictMono m)
    (hf : ProfileLimit (stretch OPAC038.Limit.alpha) x m f)
    {z w : ℕ → ℂ} {a b : ℂ} (hz : Tendsto z atTop (𝓝 a)) (hw : Tendsto w atTop (𝓝 b))
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hai : 0 < a.im) (hbi : 0 < b.im)
    (hca : a * deriv (limitPhase x (1 - 1/(j:ℝ))) a = ((q + 1/(j:ℝ) : ℝ) : ℂ))
    (hcb : b * deriv (limitPhase x (1 - 1/(j:ℝ))) b = (q : ℂ)) :
    ∃ c : ℝ, 0 < c ∧
      balancedInteraction (limitCouplingCoeff x (1 - 1/(j:ℝ))) a b = (c : ℂ) ∧
      Tendsto (fun i => balancedInteraction (columnCouplingCoeff (f i)
        (paperRank q L j (m i) : ℝ)) (z i) (w i)) atTop (𝓝 (c : ℂ)) := by
  obtain ⟨c,hc,hc'⟩ := balanced_interaction_pos (limitCouplingCoeff x (1 - 1/(j:ℝ))) hai hbi
    (cluster_saddles_distinct hj hca hcb)
  refine ⟨c,hc,hc',?_⟩
  rw [← hc']
  exact paper_interaction_limit q hq L hL j hj hm hf hz hw ha hb hai

end Hopkins
