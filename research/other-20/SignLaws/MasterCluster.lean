import SignLaws.MasterGauss

/-!
# The limit for one cluster

All nodes of a cluster run over the same moving loop. After division by the size at the
saddle, the integrand has an integrable bound and a limit in every cell. The limit is zero
unless half of the nodes are at each saddle.
-/
noncomputable section
namespace SignLaws.Master
open Hopkins MeasureTheory OPAC038 Finset Filter Topology Metric
open scoped ComplexConjugate

variable {m N g₀ : ℕ} {g : ℂ → ℂ} {G : ℕ → ℂ → ℂ} {q u t : ℝ} {k r : ℕ → ℕ} {a : ℂ} {z : ℕ → ℂ}

/-- The two parameters of the saddles, the same for all nodes. -/
def twin (t : ℝ) : Fin N → Bool → ℝ := fun _ s => if s then t else 1-t

/-- Everything known about one cluster along the sequence. -/
structure Moving (g : ℂ → ℂ) (G : ℕ → ℂ → ℂ) (q u t : ℝ) (k r : ℕ → ℕ) (a : ℂ) (z : ℕ → ℂ) :
    Prop where
  peak : PeakWitness g q u a
  inside : t ∈ Set.Ioo (0:ℝ) 1
  value : peak.curve t = a
  limit : AnalyticOnNhd ℂ g (ball 0 1)
  phase : ∀ᶠ i in atTop, AnalyticOnNhd ℂ (G i) (ball 0 1)
  close : TendstoLocallyUniformlyOn G g atTop (ball 0 1)
  real : ∀ y ∈ ball (0:ℂ) 1, g (conj y) = conj (g y)
  reals : ∀ᶠ i in atTop, ∀ y ∈ ball (0:ℂ) 1, G i (conj y) = conj (G i y)
  grow : Tendsto r atTop atTop
  ratio : Tendsto (fun i => (k i:ℝ)/r i) atTop (𝓝 q)
  node : Tendsto z atTop (𝓝 a)
  critical : ∀ᶠ i in atTop, z i * deriv (G i) (z i) = ((k i:ℝ)/r i:ℝ)

variable (h : Moving g G q u t k r a z)

def Moving.loop (h : Moving g G q u t k r a z) (i : ℕ) : ℝ → ℂ := h.peak.movingCurve (z i)

def Moving.nodes (h : Moving g G q u t k r a z) (N i : ℕ) : (Fin N → ℝ) → Fin N → ℂˣ :=
  loopNodes (fun _ => h.loop i)

/-- The integrand of a cluster divided by its size. -/
def Moving.integrand (h : Moving g G q u t k r a z) (m g₀ : ℕ) (i : ℕ) (y : Fin (2*m) → ℝ) : ℂ :=
  loopJac (fun _ => h.loop i) y * (∏ j, clusterTerm (k i) (G i) (r i) (h.nodes (2*m) i y j)) *
    doubleWeyl (h.nodes (2*m) i y) * oneRowSchur (fun j => (h.nodes (2*m) i y j:ℂ)⁻¹) g₀ *
    (((r i:ℝ)^(m^2) / Real.exp (2*m*(r i*cost (G i) ((k i:ℝ)/r i) (z i))):ℝ):ℂ)

def Moving.pace (h : Moving g G q u t k r a z) : ℝ := ‖rawTangent h.peak.curve t‖

theorem Moving.pace_pos (h : Moving g G q u t k r a z) : 0 < h.pace := by
  have p := (h.peak.peaks_of_value h.inside h.value).1
  exact norm_pos_iff.mpr (raw_tangent_ne_zero p
    (h.peak.curve_spec.1.ne_zero (Set.Ioo_subset_Icc_self h.inside)))

theorem Moving.other (h : Moving g G q u t k r a z) : 1-t ∈ Set.Ioo (0:ℝ) 1 := by
  constructor <;> linarith [h.inside.1,h.inside.2]

theorem Moving.pace_other (h : Moving g G q u t k r a z) :
    ‖rawTangent h.peak.curve (1-t)‖ = h.pace := by
  obtain ⟨p,p'⟩ := h.peak.peaks_of_value h.inside h.value
  have hc := h.peak.curve_spec.2.2.1
  have d1 : HasDerivAt (fun x => conj (h.peak.curve x)) (conj (deriv h.peak.curve t)) t :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (p.1.differentiableAt (by norm_num)).hasDerivAt
  have d2 := (p'.1.differentiableAt (by norm_num)).hasDerivAt.scomp t
    ((hasDerivAt_id' t).const_sub 1)
  have e : (fun s : ℝ => h.peak.curve (1-s)) =ᶠ[𝓝 t] fun s => conj (h.peak.curve s) := by
    filter_upwards [isOpen_Ioo.mem_nhds h.inside] with s hs
    exact hc s ⟨hs.1.le,hs.2.le⟩
  have d3 := d2.unique (d1.congr_of_eventuallyEq e)
  have d4 : ‖deriv h.peak.curve (1-t)‖ = ‖deriv h.peak.curve t‖ := by
    have := congrArg norm d3
    simpa using this
  rw [Moving.pace,rawTangent,rawTangent,norm_div,norm_div,norm_mul,norm_mul,d4,
    hc t (Set.Ioo_subset_Icc_self h.inside),Complex.norm_conj]

theorem Moving.ne_zero (h : Moving g G q u t k r a z) : a ≠ 0 := by
  have := h.peak.data.2.1
  rintro rfl; simp at this

theorem Moving.sides (h : Moving g G q u t k r a z) : Sides (twin (N := N) t) := by
  refine ⟨fun j b => ?_,fun j => by simp [twin],fun j => ?_⟩
  · cases b
    · simpa [twin] using h.other
    · simpa [twin] using h.inside
  · intro e
    have e' : t = 1/2 := by simpa [twin] using e
    have c := h.peak.curve_spec.2.2.1 t (Set.Ioo_subset_Icc_self h.inside)
    rw [show 1-t = t by linarith,h.value] at c
    have := congrArg Complex.im c
    rw [Complex.conj_im] at this
    linarith [h.peak.data.2.1]

theorem Moving.root (h : Moving g G q u t k r a z) :
    Tendsto (fun i => √(r i:ℝ)) atTop atTop := OPAC038.Limit.grow_sqrt.comp h.grow

/-- A node of a cell, as a local node on the original curve. -/
theorem Moving.spot_node (h : Moving g G q u t k r a z) (i : ℕ) (σ : Fin N → Bool)
    (x : Fin N → ℝ) (j : Fin N) :
    h.nodes N i (spot (twin t) (fun _ => h.pace) (r i) σ x) j =
      localNode h.peak.curve (if σ j then t else 1-t) a (z i) (√(r i:ℝ)) (x j) := by
  have e : spot (twin t) (fun _ => h.pace) (r i) σ x j =
      localParameter h.peak.curve (if σ j then t else 1-t) (√(r i:ℝ)) (x j) := by
    cases s : σ j
    · simp only [spot,localParameter,twin,s,Bool.false_eq_true,if_false,h.pace_other]
    · simp only [spot,localParameter,twin,s,if_true]; rfl
  rw [localNode,← e]; rfl

theorem Moving.spot_jac (h : Moving g G q u t k r a z) (i : ℕ) (σ : Fin N → Bool)
    (x : Fin N → ℝ) (j : Fin N) :
    logJac (h.loop i) (spot (twin t) (fun _ => h.pace) (r i) σ x j) =
      logJac (movePoint a (z i) ∘ h.peak.curve)
        (localParameter h.peak.curve (if σ j then t else 1-t) (√(r i:ℝ)) (x j)) := by
  have e : spot (twin t) (fun _ => h.pace) (r i) σ x j =
      localParameter h.peak.curve (if σ j then t else 1-t) (√(r i:ℝ)) (x j) := by
    cases s : σ j
    · simp only [spot,localParameter,twin,s,Bool.false_eq_true,if_false,h.pace_other]
    · simp only [spot,localParameter,twin,s,if_true]; rfl
  rw [← e]; rfl

theorem Moving.node_limit (h : Moving g G q u t k r a z) (σ : Fin N → Bool) (x : Fin N → ℝ)
    (j : Fin N) :
    Tendsto (fun i => (h.nodes N i (spot (twin t) (fun _ => h.pace) (r i) σ x) j:ℂ)) atTop
      (𝓝 (saddle a (σ j))) := by
  simp only [h.spot_node]
  obtain ⟨l,l'⟩ := h.peak.local_limits h.inside h.value h.node h.root (x j)
  cases s : σ j
  · simpa [saddle,s] using l'
  · simpa [saddle,s] using l

/-- What holds on the loop from some index on. -/
theorem Moving.bounds (h : Moving g G q u t k r a z) :
    ∃ A B D Λ δ : ℝ, 0 < A ∧ A < 1 ∧ 0 < B ∧ 0 < D ∧ 0 < Λ ∧ 0 < δ ∧ ∀ᶠ i in atTop, 0 < r i ∧
      AnalyticOnNhd ℂ (G i) (ball 0 1) ∧
      OneTurn (h.loop i) ∧ ContDiffOn ℝ 1 (h.loop i) (Set.Icc 0 1) ∧
      (∀ s ∈ Set.Icc (0:ℝ) 1, ‖h.loop i s‖ ≤ A ∧ ‖(h.loop i s)⁻¹‖ ≤ B ∧ ‖logJac (h.loop i) s‖ ≤ D) ∧
      (∀ s ∈ Set.Icc (0:ℝ) 1, ∀ s' ∈ Set.Icc (0:ℝ) 1, ‖h.loop i s - h.loop i s'‖ ≤ Λ*|s-s'|) ∧
      (∀ s ∈ Set.Icc (0:ℝ) 1, cost (G i) ((k i:ℝ)/r i) (h.loop i s) ≤
        cost (G i) ((k i:ℝ)/r i) (z i) - δ * tcPeakSq t s) := by
  obtain ⟨A,B,D,hA,hA',hB,hD,hb⟩ := h.peak.movingCurve_bounds h.node
  obtain ⟨t',δ,ht',_,hv,hδ,hm⟩ := h.peak.move_quadratic h.node h.limit h.phase h.close h.reals
    h.ratio h.critical
  have tt : tcPeakSq t' = tcPeakSq t := by
    have : t' = t := by
      by_contra ne
      obtain ⟨_,_,hs,ρ,hρ,hρ',hi,_,hp,hp',_,hmax⟩ := h.peak.curve_spec
      have key (s : ℝ) (hs1 : s ∈ Set.Ioo (0:ℝ) 1) (e : h.peak.curve s = a) : s = ρ := by
        by_contra n1
        have n2 : s ≠ 1-ρ := by
          intro e2
          rw [e2,hs _ (Set.Ioo_subset_Icc_self hρ),hρ'] at e
          have := congrArg Complex.im e
          rw [Complex.conj_im] at this
          linarith
        have := hmax s (Set.Ioo_subset_Icc_self hs1) n1 n2
        rw [e] at this
        exact lt_irrefl _ this
      exact ne ((key t' ht' hv).trans (key t h.inside h.value).symm)
    rw [this]
  refine ⟨A,B,D,D*(2*Real.pi),δ,hA,hA',hB,hD,by positivity,hδ,?_⟩
  filter_upwards [hb,hm,h.phase,h.grow.eventually (eventually_gt_atTop 0)] with i b c p r0
  refine ⟨r0,p,c.1,c.2.1,b,?_,by rw [← tt]; exact c.2.2.2.2⟩
  have dd : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖derivWithin (h.loop i) (Set.Icc 0 1) s‖ ≤ D*(2*Real.pi) := by
    intro s hs
    have ne : h.loop i s ≠ 0 := c.1.ne_zero hs
    have e : derivWithin (h.loop i) (Set.Icc 0 1) s = logJac (h.loop i) s * twoPiI * h.loop i s := by
      rw [logJac]; field_simp [twoPiI_ne]; ring
    have n1 : ‖twoPiI‖ = 2*Real.pi := by simp [twoPiI,abs_of_pos Real.pi_pos]
    rw [e,norm_mul,norm_mul,n1]
    have := (b s hs).1
    calc _ ≤ D*(2*Real.pi)*1 := mul_le_mul (mul_le_mul_of_nonneg_right (b s hs).2.2 (by positivity))
          (this.trans hA'.le) (norm_nonneg _) (by positivity)
      _ = _ := mul_one _
  intro s hs s' hs'
  exact (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_derivWithin_le
    (c.2.1.differentiableOn le_rfl) dd hs' hs

theorem Moving.integrable (h : Moving g G q u t k r a z) (m g₀ : ℕ) :
    ∀ᶠ i in atTop, Integrable (h.integrand m g₀ i) (cube (2*m)) := by
  obtain ⟨A,B,D,Λ,δ,hA,hA',hB,hD,hΛ,hδ,hb⟩ := h.bounds
  filter_upwards [hb] with i hi
  obtain ⟨r0,hG,hw,hs,hn,-,-⟩ := hi
  let Q : Set (Fin (2*m) → ℝ) := Set.univ.pi fun _ => Set.Icc (0:ℝ) 1
  have cQ : IsCompact Q := isCompact_univ_pi fun _ => isCompact_Icc
  have pr (j : Fin (2*m)) : Set.MapsTo (fun y : Fin (2*m) → ℝ => y j) Q (Set.Icc 0 1) :=
    fun y hy => hy j (Set.mem_univ j)
  have cj (j : Fin (2*m)) : ContinuousOn (fun y : Fin (2*m) → ℝ => y j) Q :=
    (continuous_apply j).continuousOn
  have nd (j : Fin (2*m)) : ContinuousOn (fun y => (h.nodes (2*m) i y j:ℂ)) Q := by
    refine (hw.cont.comp (cj j) (pr j)).congr fun y hy => ?_
    exact hw.unit_eq (pr j hy)
  have jac : ContinuousOn (loopJac fun _ : Fin (2*m) => h.loop i) Q := by
    unfold loopJac
    exact continuousOn_finset_prod _ fun j _ => (hw.jac_cont hs).comp (cj j) (pr j)
  have ne (j : Fin (2*m)) (y : Fin (2*m) → ℝ) : (h.nodes (2*m) i y j:ℂ) ≠ 0 := Units.ne_zero _
  have term (j : Fin (2*m)) : ContinuousOn (fun y => clusterTerm (k i) (G i) (r i)
      (h.nodes (2*m) i y j)) Q := by
    unfold clusterTerm
    refine (((nd j).pow _).inv₀ fun y _ => pow_ne_zero _ (ne j y)).mul ?_
    refine Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul ?_)
    refine hG.continuousOn.comp (nd j) fun y hy => ?_
    rw [mem_ball_zero_iff]
    have e : (h.nodes (2*m) i y j:ℂ) = h.loop i (y j) := hw.unit_eq (pr j hy)
    rw [e]
    exact (hn _ (pr j hy)).1.trans_lt hA'
  have weyl : ContinuousOn (fun y => doubleWeyl (h.nodes (2*m) i y)) Q := by
    simp only [doubleWeyl,weyl_gaussian_product,weylPair]
    refine continuousOn_finset_prod _ fun p _ => ?_
    exact (continuousOn_const.sub ((nd _).div (nd _) fun y _ => ne _ y)).mul
      (continuousOn_const.sub ((nd _).div (nd _) fun y _ => ne _ y))
  have sch : ContinuousOn (fun y => oneRowSchur (fun j => (h.nodes (2*m) i y j:ℂ)⁻¹) g₀) Q := by
    intro y hy
    exact one_row_reciprocal_limit (fun j => (nd j) y hy) (fun j => ne j y) g₀
  have all : ContinuousOn (h.integrand m g₀ i) Q := by
    unfold Moving.integrand
    exact (((jac.mul (continuousOn_finset_prod _ fun j _ => term j)).mul weyl).mul sch).mul
      continuousOn_const
  have := all.integrableOn_compact (μ := volume) cQ
  rw [cube_restrict]
  exact this.mono_set (Set.pi_mono fun _ _ => Set.Ioc_subset_Icc_self)

/-! ### The bound -/

theorem radius_integrable {κ : ℝ} (hk : 0 < κ) (c : ℕ) :
    Integrable (fun x : Fin N → ℝ => Real.exp (-(κ*gaussianRadius x)) * (4*gaussianRadius x)^c) := by
  have hi := Integrable.fintype_prod (f := fun (_ : Fin N) (t : ℝ) => Real.exp (-(κ/2)*t^2))
    (fun _ => integrable_exp_neg_mul_sq (by positivity : (0:ℝ) < κ/2))
  have cont : Continuous (fun x : Fin N → ℝ =>
      Real.exp (-(κ*gaussianRadius x)) * (4*gaussianRadius x)^c) :=
    (continuous_const.mul gaussian_radius_continuous).neg.rexp.mul
      ((continuous_const.mul gaussian_radius_continuous).pow c)
  refine (hi.const_mul ((8/κ)^c*(c.factorial:ℝ))).mono' cont.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have r0 := gaussian_radius_nonneg x
  have p0 : 0 ≤ κ/2*gaussianRadius x := by positivity
  have f0 : (0:ℝ) < c.factorial := Nat.cast_pos.mpr c.factorial_pos
  have b := (div_le_iff₀ f0).mp (Real.pow_div_factorial_le_exp _ p0 c)
  rw [Real.norm_of_nonneg (by positivity),← Real.exp_sum,← mul_sum,← gaussianRadius]
  have e1 : (4*gaussianRadius x)^c = (8/κ)^c * (κ/2*gaussianRadius x)^c := by
    rw [← mul_pow]; congr 1; field_simp; ring
  have e2 : Real.exp (-(κ*gaussianRadius x)) =
      Real.exp (-(κ/2)*gaussianRadius x) * Real.exp (-(κ/2*gaussianRadius x)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e1,e2]
  have e3 : Real.exp (-(κ/2*gaussianRadius x)) * Real.exp (κ/2*gaussianRadius x) = 1 := by
    rw [← Real.exp_add]; simp
  calc _ = Real.exp (-(κ/2)*gaussianRadius x) * (8/κ)^c * (Real.exp (-(κ/2*gaussianRadius x)) *
        (κ/2*gaussianRadius x)^c) := by ring
    _ ≤ Real.exp (-(κ/2)*gaussianRadius x) * (8/κ)^c * (Real.exp (-(κ/2*gaussianRadius x)) *
        (Real.exp (κ/2*gaussianRadius x) * c.factorial)) := by gcongr
    _ = (8/κ)^c * c.factorial * Real.exp (-(κ/2)*gaussianRadius x) *
        (Real.exp (-(κ/2*gaussianRadius x)) * Real.exp (κ/2*gaussianRadius x)) := by ring
    _ = _ := by rw [e3,mul_one]

/-- The nodes at the upper saddle. -/
def ups (σ : Fin N → Bool) : Finset ℕ := (univ.filter fun j => σ j = true).image Fin.val

theorem mem_ups {σ : Fin N → Bool} {j : Fin N} : j.val ∈ ups σ ↔ σ j = true := by
  simp [ups,Fin.val_inj]

theorem ups_card (σ : Fin N → Bool) : (ups σ).card = (univ.filter fun j => σ j = true).card :=
  card_image_of_injective _ Fin.val_injective

theorem ups_sub (σ : Fin N → Bool) : ups σ ⊆ range N := by
  intro x hx
  obtain ⟨j,-,rfl⟩ := mem_image.mp hx
  exact mem_range.mpr j.isLt

theorem mem_same {σ : Fin N → Bool} {p : Fin N × Fin N} :
    p ∈ collisionPairs N (ups σ) ↔ p.1 < p.2 ∧ σ p.1 = σ p.2 := by
  rw [mem_collisionPairs,mem_ups,mem_ups]
  cases σ p.1 <;> cases σ p.2 <;> simp

/-- The number of extra inverse powers of the rank in a cell. -/
theorem spare (σ : Fin (2*m) → Bool) : ∃ ex : ℕ, (collisionPairs (2*m) (ups σ)).card + m = m^2 + ex ∧
    (¬ Even m σ → 1 ≤ ex) ∧ (Even m σ → ex = 0) := by
  have c := collisionPairs_count (ups_sub σ)
  have hs : (ups σ).card ≤ 2*m := by simpa using card_le_card (ups_sub σ)
  have ev : Even m σ ↔ (ups σ).card = m := by rw [Even,ups_card]
  rw [ev]
  generalize (ups σ).card = s at *
  generalize (collisionPairs (2*m) (ups σ)).card = c' at *
  obtain ⟨s',e⟩ := Nat.exists_eq_add_of_le hs
  have e2 : 2*m - s = s' := by omega
  rw [e2] at c
  zify at c e
  have key : (2*c'+2*m - 2*m^2 : ℤ) = 2*(s-m)^2 := by
    have : (s':ℤ) = 2*m-s := by linarith
    rw [this] at c; linarith [c, show (s:ℤ)^2+(2*m-s)^2 = 2*m^2+2*(s-m)^2 by ring]
  have nn := sq_nonneg ((s:ℤ)-m)
  refine ⟨c'+m-m^2,?_,fun h => ?_,fun h => ?_⟩
  · have : (m:ℤ)^2 ≤ c'+m := by linarith
    have : m^2 ≤ c'+m := by exact_mod_cast this
    omega
  · have : 0 < ((s:ℤ)-m)^2 := by
      have : (s:ℤ)-m ≠ 0 := by intro q; exact h (by exact_mod_cast (sub_eq_zero.mp q))
      positivity
    have : (m:ℤ)^2 < c'+m := by linarith
    have : m^2 < c'+m := by exact_mod_cast this
    omega
  · subst h
    simp only [sub_self] at key
    have : (c':ℤ)+s = s^2 := by linarith
    have : c'+s = s^2 := by exact_mod_cast this
    omega

theorem Moving.estimate (h : Moving g G q u t k r a z) (m g₀ : ℕ) (σ : Fin (2*m) → Bool) {ex : ℕ}
    (hex : (collisionPairs (2*m) (ups σ)).card + m = m^2 + ex) :
    ∃ D : (Fin (2*m) → ℝ) → ℝ, Integrable D ∧ (∀ x, 0 ≤ D x) ∧ ∀ᶠ i in atTop, ∀ x,
      ‖piece (twin t) (fun _ => h.pace) (r i) σ (h.integrand m g₀ i) x‖ ≤ D x * ((r i:ℝ)^ex)⁻¹ := by
  obtain ⟨A,B,D,Λ,δ,hA,hA',hB,hD,hΛ,hδ,hb⟩ := h.bounds
  obtain ⟨M,hM,hMb⟩ := oneRowSchur_bounded (2*m) g₀ hB.le
  have pc := h.pace_pos
  let c := (collisionPairs (2*m) (ups σ)).card
  let CB := collisionBound (2*m) (ups σ) ((Λ/h.pace)^2) B
  have CB0 : 0 ≤ CB := by unfold CB collisionBound; positivity
  let κ := δ/h.pace^2
  have κ0 : 0 < κ := by positivity
  refine ⟨fun x => (h.pace^(2*m))⁻¹*D^(2*m)*CB*M*(Real.exp (-(κ*gaussianRadius x)) *
      (4*gaussianRadius x)^c),(radius_integrable κ0 c).const_mul _,fun x => ?_,?_⟩
  · have := gaussian_radius_nonneg x
    positivity
  filter_upwards [hb] with i hi x
  obtain ⟨r0,-,hw,-,hn,hL,hc⟩ := hi
  have rp : (0:ℝ) < r i := Nat.cast_pos.mpr r0
  have sp := Real.sqrt_pos.mpr rp
  have rad := gaussian_radius_nonneg x
  by_cases mem : spot (twin t) (fun _ => h.pace) (r i) σ x ∈ cell (twin t) σ
  swap
  · rw [piece_off mem,norm_zero]; positivity
  set y := spot (twin t) (fun _ => h.pace) (r i) σ x with hy
  have yI (j) : y j ∈ Set.Icc (0:ℝ) 1 := Set.Ioc_subset_Icc_self (mem j).1
  let w := h.nodes (2*m) i y
  have we (j) : (w j:ℂ) = h.loop i (y j) := hw.unit_eq (yI j)
  have w1 (j) : ‖(w j:ℂ)‖ ≤ 1 := by rw [we]; exact (hn _ (yI j)).1.trans hA'.le
  have w2 (j) : ‖(w j:ℂ)⁻¹‖ ≤ B := by rw [we]; exact (hn _ (yI j)).2.1
  have ys (j) : y j - twin t j (σ j) = x j/h.pace/√(r i:ℝ) := by
    rw [hy]; simp only [spot]; ring
  -- the Jacobian
  have bJ : ‖loopJac (fun _ : Fin (2*m) => h.loop i) y‖ ≤ D^(2*m) := by
    rw [loopJac,norm_prod]
    calc _ ≤ ∏ _j : Fin (2*m), D := prod_le_prod (fun _ _ => norm_nonneg _)
          fun j _ => (hn _ (yI j)).2.2
      _ = _ := by simp
  -- the exponentials
  let c0 := cost (G i) ((k i:ℝ)/r i) (z i)
  have bT : ‖∏ j, clusterTerm (k i) (G i) (r i) (w j)‖ ≤
      Real.exp (2*m*(r i*c0)) * Real.exp (-(κ*gaussianRadius x)) := by
    rw [norm_prod]
    have one (j) : ‖clusterTerm (k i) (G i) (r i) (w j)‖ ≤
        Real.exp (r i*c0) * Real.exp (-(κ*x j^2)) := by
      rw [clusterTerm_norm _ _ rp,← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have q1 := hc _ (yI j)
      have q2 := h.sides.near mem j
      rw [ys j] at q2
      have q3 : (x j/h.pace/√(r i:ℝ))^2 = x j^2/h.pace^2/r i := by
        rw [div_pow,div_pow,Real.sq_sqrt rp.le]
      rw [q3] at q2
      have q4 : δ*(x j^2/h.pace^2/r i) ≤ δ*tcPeakSq t (y j) := by
        refine mul_le_mul_of_nonneg_left ?_ hδ.le
        simpa [twin] using q2
      have q5 : r i*cost (G i) ((k i:ℝ)/r i) (w j) ≤ r i*(c0 - δ*(x j^2/h.pace^2/r i)) := by
        refine mul_le_mul_of_nonneg_left ?_ rp.le
        rw [we]; exact q1.trans (by linarith)
      refine q5.trans_eq ?_
      simp only [κ]; field_simp; ring
    refine (prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => one j).trans_eq ?_
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← Real.exp_nat_mul,← Real.exp_sum,
      gaussianRadius,mul_sum,sum_neg_distrib]
    push_cast; rfl
  -- the squared Vandermonde product
  have bW : ‖doubleWeyl w‖ ≤ CB*(4*gaussianRadius x)^c/(r i:ℝ)^c := by
    have ctl : CollisionControl (ups σ) ((√(r i:ℝ):ℝ):ℂ) w ((Λ/h.pace)^2) (4*gaussianRadius x) := by
      intro p hp
      have sm := (mem_same.mp hp).2
      have d : y p.1 - y p.2 = (x p.1-x p.2)/h.pace/√(r i:ℝ) := by
        have a1 := ys p.1
        have a2 := ys p.2
        have : twin (N := 2*m) t p.1 (σ p.1) = twin t p.2 (σ p.2) := by rw [sm]; rfl
        rw [this] at a1
        rw [sub_div,sub_div,← a1,← a2]; ring
      have l := hL _ (yI p.1) _ (yI p.2)
      rw [← we,← we,d] at l
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg sp.le]
      have l2 : √(r i:ℝ)*‖(w p.1:ℂ)-w p.2‖ ≤ Λ/h.pace*|x p.1-x p.2| := by
        refine (mul_le_mul_of_nonneg_left l sp.le).trans_eq ?_
        rw [abs_div,abs_div,abs_of_pos pc,abs_of_pos sp]; field_simp; ring
      calc _ ≤ (Λ/h.pace*|x p.1-x p.2|)^2 := pow_le_pow_left₀ (by positivity) l2 2
        _ = (Λ/h.pace)^2*(x p.1-x p.2)^2 := by rw [mul_pow,sq_abs]
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have b1 : x p.1^2 ≤ gaussianRadius x :=
            single_le_sum (f := fun j => x j^2) (fun _ _ => sq_nonneg _) (mem_univ _)
          have b2 : x p.2^2 ≤ gaussianRadius x :=
            single_le_sum (f := fun j => x j^2) (fun _ _ => sq_nonneg _) (mem_univ _)
          nlinarith [sq_nonneg (x p.1+x p.2)]
    have := doubleWeyl_scaled_bound w1 w2 ctl
    rw [← Complex.ofReal_pow,Real.sq_sqrt rp.le,norm_mul,norm_pow,Complex.norm_real,
      Real.norm_of_nonneg rp.le] at this
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact this
  have bS : ‖oneRowSchur (fun j => (w j:ℂ)⁻¹) g₀‖ ≤ M := hMb _ w2
  have vol : (∏ _j : Fin (2*m), h.pace*√(r i:ℝ)) = h.pace^(2*m)*(r i:ℝ)^m := by
    rw [prod_const,card_univ,Fintype.card_fin,mul_pow,pow_mul (√(r i:ℝ)),Real.sq_sqrt rp.le]
  unfold piece
  rw [← hy,Set.indicator_of_mem mem,norm_smul,vol,Real.norm_of_nonneg (by positivity)]
  unfold Moving.integrand
  rw [norm_mul,norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  set E := Real.exp (2*m*(r i*c0)) with hE
  have E0 : 0 < E := Real.exp_pos _
  calc _ ≤ (h.pace^(2*m)*(r i:ℝ)^m)⁻¹ * (D^(2*m) * (E*Real.exp (-(κ*gaussianRadius x))) *
        (CB*(4*gaussianRadius x)^c/(r i:ℝ)^c) * M * ((r i:ℝ)^(m^2)/E)) := by gcongr
    _ = (h.pace^(2*m))⁻¹*D^(2*m)*CB*M*(Real.exp (-(κ*gaussianRadius x)) *
        (4*gaussianRadius x)^c) * ((r i:ℝ)^(m^2)/((r i:ℝ)^c*(r i:ℝ)^m)) := by
      field_simp; ring
    _ = _ := by
      congr 1
      rw [← pow_add,show c+m = m^2+ex from hex,pow_add]
      field_simp

/-! ### The limit -/

theorem Moving.bases (h : Moving g G q u t k r a z) {σ : Fin (2*m) → Bool} (hσ : Even m σ) :
    ∀ᶠ i in atTop, (∀ s, tcBase (k i) (G i) (r i) (saddle (z i) s) ≠ 0) ∧
      ∏ j, tcBase (k i) (G i) (r i) (saddle (z i) (σ j)) =
        ((Real.exp (2*m*(r i*cost (G i) ((k i:ℝ)/r i) (z i))):ℝ):ℂ) := by
  obtain ⟨E,h1,h2⟩ := hσ.split
  filter_upwards [h.node.eventually_ne h.ne_zero,h.reals,h.grow.eventually (eventually_gt_atTop 0),
    h.node.norm.eventually_lt_const h.peak.data.1] with i ne hc r0 hb
  have rp : (0:ℝ) < r i := Nat.cast_pos.mpr r0
  refine ⟨fun s => ?_,?_⟩
  · unfold tcBase
    exact mul_ne_zero (inv_ne_zero (pow_ne_zero _ (saddle_ne ne s))) (Complex.exp_ne_zero _)
  · rw [← Equiv.prod_comp E,Fintype.prod_sum_type]
    simp only [h1,h2,saddle,if_true,Bool.false_eq_true,if_false,prod_const,card_univ,Fintype.card_fin]
    rw [← mul_pow,tcBase_pair (k i) rp ne (hc _ (mem_ball_zero_iff.mpr hb)),← Complex.ofReal_pow,
      ← Real.exp_nat_mul]
    congr 2; ring

theorem Moving.limit_at (h : Moving g G q u t k r a z) (g₀ : ℕ) {σ : Fin (2*m) → Bool}
    (hσ : Even m σ) {κ : ℝ} (hκ : oppositeSaddles a = ((κ^2:ℝ):ℂ)) (x : Fin (2*m) → ℝ) :
    Tendsto (fun i => piece (twin t) (fun _ => h.pace) (r i) σ (h.integrand m g₀ i) x) atTop
      (𝓝 (mixed (saddleBeta g q a) (unitTangent h.peak.curve t) κ σ x *
        ((‖a‖⁻¹^g₀ * gegen m g₀ (a.re/‖a‖) : ℝ):ℂ))) := by
  set α := unitTangent h.peak.curve t with hα
  obtain ⟨ex,e1,-,e3⟩ := spare σ
  rw [e3 hσ,add_zero] at e1
  set c := (collisionPairs (2*m) (ups σ)).card with hc
  let y := fun i => spot (twin t) (fun _ => h.pace) (r i) σ x
  let w := fun i => h.nodes (2*m) i (y i)
  have wl (j) : Tendsto (fun i => (w i j:ℂ)) atTop (𝓝 (saddle a (σ j))) := h.node_limit σ x j
  have an := h.ne_zero
  obtain ⟨pk,pk'⟩ := h.peak.peaks_of_value h.inside h.value
  have c1 := h.peak.curve_spec.1.ne_zero (Set.Ioo_subset_Icc_self h.inside)
  have c2 := h.peak.curve_spec.1.ne_zero (Set.Ioo_subset_Icc_self h.other)
  have cv : h.peak.curve (1-t) = conj a := by
    rw [h.peak.curve_spec.2.2.1 _ (Set.Ioo_subset_Icc_self h.inside),h.value]
  have ut : unitTangent h.peak.curve (1-t) = conj α :=
    unit_tangent_conj h.peak.curve_spec.2.2.1 h.inside pk pk'
  -- the local factors
  let f := fun i j => tcLocalFactor h.peak.curve (if σ j then t else 1-t) a (z i)
    (saddle (z i) (σ j)) (r i) (k i) (G i) (x j)
  have fl (j) : Tendsto (fun i => f i j) atTop (𝓝 (if σ j then tcDensity (saddleBeta g q a) α (x j)
      else conj (tcDensity (saddleBeta g q a) α (x j)))) := by
    obtain ⟨l,l'⟩ := h.peak.tc_local_pair h.inside h.value h.limit h.phase h.close h.real h.reals
      h.grow h.ratio h.node h.critical (x j)
    cases s : σ j
    · simpa [f,s,saddle] using l'
    · simpa [f,s,saddle] using l
  -- the squared Vandermonde product
  let S := collisionPairs (2*m) (ups σ)
  let pf := fun i (p : Fin (2*m) × Fin (2*m)) =>
    (if p ∈ S then ((√(r i:ℝ):ℝ):ℂ)^2 else 1) * weylPair (w i p.1) (w i p.2)
  have pl (p) (hp : p ∈ gaussianPairs (2*m)) : Tendsto (fun i => pf i p) atTop
      (𝓝 (pairPart α κ (σ p.1) (σ p.2) (x p.1) (x p.2) *
        pairPart α κ (σ p.2) (σ p.1) (x p.2) (x p.1))) := by
    by_cases sm : σ p.1 = σ p.2
    · have mS : p ∈ S := mem_same.mpr ⟨(mem_filter.mp hp).2,sm⟩
      simp only [pf,mS,if_true]
      rw [sm,pairPart_same]
      have w1 := wl p.1
      have w2 := wl p.2
      rw [sm] at w1
      cases s : σ p.2
      · rw [s] at w1 w2 sm
        have d := localNode_differences h.peak.data.2.1 h.node h.root
          (pk'.1.differentiableAt (by norm_num)) c2 x p.1 p.2
        rw [cv,ut] at d
        have := weylPair_scaled_limit (s := fun i => ((√(r i:ℝ):ℝ):ℂ)) (α := conj α)
          (x := x p.1) (y := x p.2) w1 w2 (saddle_ne an _) (by
            simpa only [w,y,h.spot_node,sm,s,Bool.false_eq_true,if_false,saddle] using d)
        simpa using this
      · rw [s] at w1 w2 sm
        have d := localNode_differences h.peak.data.2.1 h.node h.root
          (pk.1.differentiableAt (by norm_num)) c1 x p.1 p.2
        rw [h.value,← hα] at d
        have := weylPair_scaled_limit (s := fun i => ((√(r i:ℝ):ℝ):ℂ)) (α := α)
          (x := x p.1) (y := x p.2) w1 w2 (saddle_ne an _) (by
            simpa only [w,y,h.spot_node,sm,s,if_true,saddle] using d)
        simpa using this
    · have mS : p ∉ S := fun q => sm (mem_same.mp q).2
      simp only [pf,mS,if_false,one_mul]
      have e : pairPart α κ (σ p.1) (σ p.2) (x p.1) (x p.2) *
          pairPart α κ (σ p.2) (σ p.1) (x p.2) (x p.1) = weylPair (saddle a (σ p.1)) (saddle a (σ p.2)) := by
        have : (κ:ℂ)*κ = oppositeSaddles a := by rw [hκ]; push_cast; ring
        simp only [pairPart,sm,Ne.symm sm,if_false,this,weylPair,oppositeSaddles]
        cases s1 : σ p.1 <;> cases s2 : σ p.2
        · exact absurd (s1.trans s2.symm) sm
        · simp only [saddle,if_true,Bool.false_eq_true,if_false]; ring
        · simp only [saddle,if_true,Bool.false_eq_true,if_false]
        · exact absurd (s1.trans s2.symm) sm
      rw [e]
      exact (tendsto_const_nhds.sub ((wl _).div (wl _) (saddle_ne an _))).mul
        (tendsto_const_nhds.sub ((wl _).div (wl _) (saddle_ne an _)))
  have sl := one_row_reciprocal_limit wl (fun j => saddle_ne an _) g₀
  rw [schur_even hσ an] at sl
  have all := ((tendsto_finset_prod univ fun j _ => fl j).mul
    (tendsto_finset_prod (gaussianPairs (2*m)) pl)).mul sl
  refine Tendsto.congr' ?_ all
  filter_upwards [h.bases hσ,h.grow.eventually (eventually_gt_atTop 0),
    spot_mem (v := fun _ => h.pace) (R := fun i => (r i:ℝ)) h.sides
      (tendsto_natCast_atTop_atTop.comp h.grow) σ x] with i hb r0 mem
  obtain ⟨b0,bp⟩ := hb
  have rp : (0:ℝ) < r i := Nat.cast_pos.mpr r0
  have rc : ((r i:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr rp.ne'
  have pc := h.pace_pos
  have pcc : (h.pace:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pc.ne'
  set E := Real.exp (2*m*(r i*cost (G i) ((k i:ℝ)/r i) (z i))) with hE
  have E0 : (E:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have vol : (∏ _j : Fin (2*m), h.pace*√(r i:ℝ)) = h.pace^(2*m)*(r i:ℝ)^m := by
    rw [prod_const,card_univ,Fintype.card_fin,mul_pow,pow_mul (√(r i:ℝ)),Real.sq_sqrt rp.le]
  have F : ∏ j, f i j = loopJac (fun _ => h.loop i) (y i) * (∏ j, clusterTerm (k i) (G i) (r i) (w i j)) /
      ((h.pace:ℂ)^(2*m) * E) := by
    have one (j) : f i j = logJac (h.loop i) (y i j) * clusterTerm (k i) (G i) (r i) (w i j) /
        ((h.pace:ℂ) * tcBase (k i) (G i) (r i) (saddle (z i) (σ j))) := by
      have pp : ‖rawTangent h.peak.curve (if σ j then t else 1-t)‖ = h.pace := by
        cases σ j
        · simpa using h.pace_other
        · simp; rfl
      simp only [f,tcLocalFactor,tcRatio,w,y,h.spot_node,h.spot_jac,pp]
      field_simp [b0 (σ j)]
    simp only [one,prod_div_distrib,prod_mul_distrib,bp,loopJac,prod_const,card_univ,Fintype.card_fin]
  have W : ∏ p ∈ gaussianPairs (2*m), pf i p = ((r i:ℝ):ℂ)^c * doubleWeyl (w i) := by
    simp only [pf,prod_mul_distrib]
    rw [doubleWeyl,weyl_gaussian_product,prod_ite,prod_const,prod_const_one,mul_one,
      ← Complex.ofReal_pow,Real.sq_sqrt rp.le]
    congr 3
    ext p
    simp only [mem_filter]
    exact ⟨fun q => q.2,fun q => ⟨(mem_filter.mp q).1,q⟩⟩
  rw [F,W]
  unfold piece
  rw [Set.indicator_of_mem mem,vol,Complex.real_smul]
  unfold Moving.integrand
  rw [← hE]
  change _ = _ * (loopJac (fun _ => h.loop i) (y i) * (∏ j, clusterTerm (k i) (G i) (r i) (w i j)) *
    doubleWeyl (w i) * oneRowSchur (fun j => (w i j:ℂ)⁻¹) g₀ * _)
  rw [← e1]
  push_cast
  have rn : (r i:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr r0.ne'
  rw [pow_add]
  field_simp
  ring

/-- One cluster. -/
theorem Moving.local (h : Moving g G q u t k r a z) (m g₀ : ℕ) (hg : gegen m g₀ (a.re/‖a‖) ≠ 0) {e : ℝ}
    (he : 0 < e * gegen m g₀ (a.re/‖a‖)) :
    Local (twin t) (fun _ => h.pace) (fun i => (r i:ℝ)) (Even m) e (h.integrand m g₀) := by
  have an := norm_pos_iff.mpr h.ne_zero
  refine ⟨h.sides,fun _ => h.pace_pos,even_exists m,h.integrable m g₀,fun σ => ?_,fun σ => ?_⟩
  · obtain ⟨ex,e1,-,-⟩ := spare σ
    obtain ⟨D,hD,D0,hb⟩ := h.estimate m g₀ σ e1
    refine ⟨D,hD,?_⟩
    filter_upwards [hb,h.grow.eventually (eventually_gt_atTop 0)] with i hi r0 x
    refine (hi x).trans (mul_le_of_le_one_right (D0 x) (inv_le_one_of_one_le₀ (one_le_pow₀ ?_)))
    exact_mod_cast r0
  · by_cases s : Even m σ
    · obtain ⟨c,c0,hc⟩ := opposite_saddles_pos h.peak.data.2.1
      have hκ : oppositeSaddles a = (((√c)^2:ℝ):ℂ) := by rw [Real.sq_sqrt c0.le]; exact hc
      obtain ⟨n1,n2⟩ := h.peak.tc_tangent_data h.limit h.inside h.value
      obtain ⟨V,V0,hV⟩ := mixed_integral (saddleBeta g q a) (unitTangent h.peak.curve t) (√c) s n1 n2
        (Real.sqrt_pos.mpr c0).ne'
      refine ⟨_,fun x => h.limit_at g₀ s hκ x,fun q => absurd s q,fun _ =>
        ⟨V*(‖a‖⁻¹^g₀ * gegen m g₀ (a.re/‖a‖)),?_,?_⟩⟩
      · have : 0 < V*‖a‖⁻¹^g₀ := by positivity
        have := mul_pos this he
        linarith [show V*‖a‖⁻¹^g₀*(e*gegen m g₀ (a.re/‖a‖)) =
          e*(V*(‖a‖⁻¹^g₀ * gegen m g₀ (a.re/‖a‖))) by ring]
      · rw [integral_mul_const,hV]; push_cast; ring
    · refine ⟨fun _ => 0,fun x => ?_,fun _ _ => rfl,fun q => absurd q s⟩
      obtain ⟨ex,e1,e2,-⟩ := spare σ
      obtain ⟨D,hD,D0,hb⟩ := h.estimate m g₀ σ e1
      have rl : Tendsto (fun i => (r i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp h.grow
      have lim : Tendsto (fun i => D x * ((r i:ℝ)^ex)⁻¹) atTop (𝓝 0) := by
        have := (((tendsto_pow_atTop (by have := e2 s; omega : ex ≠ 0)).comp rl).inv_tendsto_atTop).const_mul (D x)
        simpa using this
      exact squeeze_zero_norm' (hb.mono fun i hi => hi x) lim

end SignLaws.Master
