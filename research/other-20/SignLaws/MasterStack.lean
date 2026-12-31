import SignLaws.MasterChain

/-!
# Several clusters: the limit

Induction over the list of clusters. The first cluster is put in front of the rest and the
cross product between them is a bounded factor with a positive limit in balanced cells.
-/
noncomputable section
namespace SignLaws.Master
open Hopkins MeasureTheory OPAC038 Finset Filter Topology Metric
open scoped ComplexConjugate

variable {g : ℂ → ℂ} {G : ℕ → ℂ → ℂ} {k : ℝ → ℕ → ℕ} {r : ℕ → ℕ}

/-- The common data: phases, their limit, the rank and the row lengths. -/
structure Stage (g : ℂ → ℂ) (G : ℕ → ℂ → ℂ) (k : ℝ → ℕ → ℕ) (r : ℕ → ℕ) : Prop where
  limit : AnalyticOnNhd ℂ g (ball 0 1)
  phase : ∀ᶠ i in atTop, AnalyticOnNhd ℂ (G i) (ball 0 1)
  close : TendstoLocallyUniformlyOn G g atTop (ball 0 1)
  real : ∀ y ∈ ball (0:ℂ) 1, g (conj y) = conj (g y)
  reals : ∀ᶠ i in atTop, ∀ y ∈ ball (0:ℂ) 1, G i (conj y) = conj (G i y)
  grow : Tendsto r atTop atTop
  ratio : ∀ q, 0 < q → Tendsto (fun i => (k q i:ℝ)/r i) atTop (𝓝 q)

/-- The conditions on one cluster. -/
structure Fits (g : ℂ → ℂ) (c : Part) : Prop where
  pos : 0 < c.q
  rows : 0 < c.m
  peak : PeakWitness g c.q c.u c.a
  sign : gegen c.m c.g c.u ≠ 0

/-- The height of a cluster. -/
def height (g : ℂ → ℂ) (c : Part) : ℝ := cost g c.q c.a

def total (g : ℂ → ℂ) (l : List Part) : ℝ := (l.map fun c => 2*c.m*height g c).sum

def signs (l : List Part) : ℝ := (l.map fun c => gegen c.m c.g c.u).prod

/-- A list of clusters with its loops and its limit. -/
structure Chain (g : ℂ → ℂ) (G : ℕ → ℂ → ℂ) (k : ℝ → ℕ → ℕ) (r : ℕ → ℕ) (l : List Part) where
  side : Fin (size l) → Bool → ℝ
  v : Fin (size l) → ℝ
  bal : (Fin (size l) → Bool) → Prop
  e : ℝ
  C : ℕ → Fin (size l) → ℝ → ℂ
  Z : (Fin (size l) → Bool) → Fin (size l) → ℂ
  Φ : ℕ → (Fin (size l) → ℝ) → ℂ
  scale : ℕ → ℝ
  A : ℝ
  B : ℝ
  unit : e = 1 ∨ e = -1
  sign : 0 < e*signs l
  loc : Local side v (fun i => (r i:ℝ)) bal e Φ
  A0 : 0 < A
  A1 : A < 1
  B0 : 0 < B
  curve : ∀ᶠ i in atTop, ∀ j, OneTurn (C i j) ∧ ContDiffOn ℝ 1 (C i j) (Set.Icc 0 1) ∧
    ∀ s ∈ Set.Icc (0:ℝ) 1, ‖C i j s‖ ≤ A ∧ ‖(C i j s)⁻¹‖ ≤ B
  nodes : ∀ σ x j, Tendsto (fun i => (loopNodes (C i) (spot side v (r i) σ x) j:ℂ)) atTop (𝓝 (Z σ j))
  away : ∀ σ j, Z σ j ≠ 0 ∧ ‖Z σ j‖ < 1 ∧ ∃ c ∈ l, Z σ j * deriv g (Z σ j) = (c.q:ℂ)
  mirror : ∀ σ, bal σ → ∃ π : Equiv.Perm (Fin (size l)), ∀ j, Z σ (π j) = conj (Z σ j)
  pos : ∀ᶠ i in atTop, 0 < scale i
  formula : ∀ᶠ i in atTop, ∀ y, loopJac (C i) y * (front (shuffles l) (tail (fun q => k q i) l)
    (loopNodes (C i) y) * Complex.exp (∑ j, ((r i:ℝ):ℂ) * G i (loopNodes (C i) y j))) =
      (scale i:ℂ) * Φ i y
  growth : Tendsto (fun i => Real.log (scale i)/r i) atTop (𝓝 (total g l))

variable (st : Stage g G k r)

theorem Stage.moving (st : Stage g G k r) {c : Part} (hc : Fits g c) :
    ∃ t z, Moving g G c.q c.u t (k c.q) r c.a z := by
  obtain ⟨z,hz,he⟩ := moving_critical st.limit st.phase st.close hc.pos (st.ratio _ hc.pos)
    hc.peak.data.1 hc.peak.data.2.2.2
  obtain ⟨_,_,_,t,ht,hv,_⟩ := hc.peak.curve_spec
  exact ⟨t,z,hc.peak,ht,hv,st.limit,st.phase,st.close,st.real,st.reals,st.grow,st.ratio _ hc.pos,hz,
    he.mono fun _ h => h.2⟩

theorem log_ratio (hr : Tendsto r atTop atTop) :
    Tendsto (fun i => Real.log (r i)/r i) atTop (𝓝 0) := by
  have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp
    (tendsto_natCast_atTop_atTop.comp hr : Tendsto (fun i => (r i:ℝ)) atTop atTop)
  simpa [Function.comp_def] using h

/-- The size of one cluster. -/
def ownScale (G : ℕ → ℂ → ℂ) (k : ℝ → ℕ → ℕ) (r : ℕ → ℕ) (c : Part) (z : ℕ → ℂ) (i : ℕ) : ℝ :=
  ((2*c.m).factorial:ℝ)⁻¹ * (Real.exp (2*c.m*(r i*cost (G i) ((k c.q i:ℝ)/r i) (z i))) / (r i:ℝ)^(c.m^2))

theorem ownScale_growth {c : Part} {t : ℝ} {z : ℕ → ℂ} (h : Moving g G c.q c.u t (k c.q) r c.a z) :
    Tendsto (fun i => Real.log (ownScale G k r c z i)/r i) atTop (𝓝 (2*c.m*height g c)) := by
  have rl : Tendsto (fun i => (r i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp h.grow
  have hb : c.a ∈ ball (0:ℂ) 1 := mem_ball_zero_iff.mpr h.peak.data.1
  have cl : Tendsto (fun i => cost (G i) ((k c.q i:ℝ)/r i) (z i)) atTop (𝓝 (height g c)) := by
    have g1 : Tendsto (fun i => G i (z i)) atTop (𝓝 (g c.a)) := by
      refine h.close.tendsto_comp (h.limit.continuousOn _ hb) hb ?_
      exact tendsto_nhdsWithin_iff.mpr ⟨h.node,h.node.eventually (isOpen_ball.mem_nhds hb)⟩
    unfold cost height
    exact (Complex.continuous_re.continuousAt.tendsto.comp g1).sub (h.ratio.mul
      ((Real.continuousAt_log (norm_ne_zero_iff.mpr h.ne_zero)).tendsto.comp h.node.norm))
  have l1 := (cl.const_mul (2*(c.m:ℝ))).add ((tendsto_const_nhds (x := Real.log ((2*c.m).factorial:ℝ)⁻¹)).div_atTop rl)
  have l2 := l1.sub ((log_ratio h.grow).const_mul ((c.m^2:ℕ):ℝ))
  simp only [add_zero,mul_zero,sub_zero] at l2
  refine l2.congr' ?_
  filter_upwards [h.grow.eventually (eventually_gt_atTop 0)] with i r0
  have rp : (0:ℝ) < r i := Nat.cast_pos.mpr r0
  have f0 : (0:ℝ) < ((2*c.m).factorial:ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))
  rw [ownScale,Real.log_mul f0.ne' (by positivity),Real.log_div (Real.exp_pos _).ne' (by positivity),
    Real.log_exp,Real.log_pow]
  field_simp; ring

theorem Moving.exact (h : Moving g G q u t (k q) r a z) {m g₀ : ℕ} (hm : 0 < m) {i : ℕ} (r0 : 0 < r i)
    (y : Fin (2*m) → ℝ) :
    loopJac (fun _ => h.loop i) y * (front univ (rowsOf (k q i) ⟨q,u,a,m,g₀⟩) (h.nodes (2*m) i y) *
      Complex.exp (∑ j, ((r i:ℝ):ℂ) * G i (h.nodes (2*m) i y j))) =
      (ownScale G k r ⟨q,u,a,m,g₀⟩ z i:ℂ) * h.integrand m g₀ i y := by
  have rc : (r i:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr r0.ne'
  have fc : front univ (rowsOf (k q i) ⟨q,u,a,m,g₀⟩) (h.nodes (2*m) i y) = _ :=
    front_cluster (k q i) ⟨q,u,a,m,g₀⟩ hm (h.nodes (2*m) i y)
  rw [fc,Complex.exp_sum]
  unfold Moving.integrand ownScale clusterTerm
  rw [prod_mul_distrib]
  set E := Real.exp (2*m*(r i*cost (G i) ((k q i:ℝ)/r i) (z i)))
  have E0 : (E:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have f0 : (((2*m).factorial:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  generalize (∏ j, ((h.nodes (2*m) i y j:ℂ)^k q i)⁻¹) = X
  push_cast at f0 ⊢
  field_simp
  ring

/-- No clusters. -/
def Chain.nil (g : ℂ → ℂ) (G : ℕ → ℂ → ℂ) (k : ℝ → ℕ → ℕ) (r : ℕ → ℕ) : Chain g G k r [] where
  side := fun j => j.elim0
  v := fun j => j.elim0
  bal := fun _ => True
  e := 1
  C := fun _ j => j.elim0
  Z := fun _ j => j.elim0
  Φ := fun _ _ => 1
  scale := fun _ => 1
  A := 1/2
  B := 1
  unit := .inl rfl
  sign := by simp [signs]
  loc := Local.nil _
  A0 := by norm_num
  A1 := by norm_num
  B0 := by norm_num
  curve := Eventually.of_forall fun _ j => j.elim0
  nodes := fun _ _ j => j.elim0
  away := fun _ j => j.elim0
  mirror := fun _ _ => ⟨1,fun j => j.elim0⟩
  pos := Eventually.of_forall fun _ => one_pos
  formula := Eventually.of_forall fun i y => by
    simp [front,shuffles,targetProduct,weylProduct,loopJac,size]
  growth := by simp [total]

/-- The product over the upper and lower nodes of a cluster is a power of a squared modulus. -/
theorem cross_positive {m b : ℕ} {σ : Fin (2*m) → Bool} (hσ : Even m σ) {a : ℂ} (ha : a ≠ 0)
    {Z : Fin b → ℂ} {π : Equiv.Perm (Fin b)} (hπ : ∀ j, Z (π j) = conj (Z j))
    (ne : ∀ j, Z j ≠ a) :
    ∃ c : ℝ, 0 < c ∧ ∏ i, ∏ j, (1 - Z j/saddle a (σ i)) = (c:ℂ) := by
  obtain ⟨E,h1,h2⟩ := hσ.split
  let P := ∏ j, (1 - Z j/a)
  have hP : P ≠ 0 := prod_ne_zero_iff.mpr fun j _ => by
    rw [sub_ne_zero]
    intro q
    exact ne j ((div_eq_one_iff_eq ha).mp q.symm)
  have hP' : ∏ j, (1 - Z j/conj a) = conj P := by
    rw [map_prod,← Equiv.prod_comp π]
    refine prod_congr rfl fun j _ => ?_
    rw [hπ,map_sub,map_one,map_div₀]
  refine ⟨Complex.normSq P^m,pow_pos (Complex.normSq_pos.mpr hP) m,?_⟩
  rw [← Equiv.prod_comp E,Fintype.prod_sum_type]
  simp only [h1,h2,saddle,if_true,Bool.false_eq_true,if_false,hP',prod_const,card_univ,Fintype.card_fin]
  rw [← mul_pow]
  change (P * conj P)^m = _
  rw [Complex.mul_conj]; push_cast; rfl

theorem Even.mirror {m : ℕ} {σ : Fin (2*m) → Bool} (hσ : Even m σ) (a : ℂ) :
    ∃ π : Equiv.Perm (Fin (2*m)), ∀ j, saddle a (σ (π j)) = conj (saddle a (σ j)) := by
  obtain ⟨E,h1,h2⟩ := hσ.split
  refine ⟨E.symm.trans ((Equiv.sumComm _ _).trans E),fun j => ?_⟩
  obtain ⟨s,rfl⟩ := E.surjective j
  cases s
  · simp [h1,h2,saddle]
  · simp [h1,h2,saddle]

variable {l : List Part} {c : Part} {t : ℝ} {z : ℕ → ℂ}

theorem Chain.sep (T : Chain g G k r l) {a : ℂ} {q : ℝ} (ha : a * deriv g a = (q:ℂ))
    (hq : ∀ d ∈ l, d.q ≠ q) (σ j) : T.Z σ j ≠ a := by
  intro e
  obtain ⟨-,-,d,hd,h⟩ := T.away σ j
  rw [e,ha] at h
  exact hq d hd (by exact_mod_cast h.symm)

theorem loops_append {a b : ℕ} (C : Fin a → ℝ → ℂ) (D : Fin b → ℝ → ℂ) (y : Fin (a+b) → ℝ) :
    loopNodes (Fin.append C D) y = Fin.append (loopNodes C (left y)) (loopNodes D (right y)) := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp [loopNodes,left,Fin.append_left]
  · simp [loopNodes,right,Fin.append_right]

theorem jac_append {a b : ℕ} (C : Fin a → ℝ → ℂ) (D : Fin b → ℝ → ℂ) (y : Fin (a+b) → ℝ) :
    loopJac (Fin.append C D) y = loopJac C (left y) * loopJac D (right y) := by
  unfold loopJac
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right]; rfl

/-- The cross product between the first cluster and the rest. -/
def between (h : Moving g G c.q c.u t (k c.q) r c.a z) (T : Chain g G k r l) (i : ℕ)
    (y : Fin (2*c.m+size l) → ℝ) : ℂ :=
  crossProduct (h.nodes (2*c.m) i (left y)) (loopNodes (T.C i) (right y))

theorem box_continuous {N : ℕ} {C : Fin N → ℝ → ℂ} (hw : ∀ j, OneTurn (C j)) (j : Fin N) :
    ContinuousOn (fun y => (loopNodes C y j:ℂ)) (Set.univ.pi fun _ => Set.Icc (0:ℝ) 1) := by
  have pr : Set.MapsTo (fun y : Fin N → ℝ => y j) (Set.univ.pi fun _ => Set.Icc (0:ℝ) 1) (Set.Icc 0 1) :=
    fun y hy => hy j (Set.mem_univ j)
  refine ((hw j).cont.comp (continuous_apply j).continuousOn pr).congr fun y hy => ?_
  exact (hw j).unit_eq (pr hy)

theorem box_strong {N : ℕ} {F : (Fin N → ℝ) → ℂ}
    (h : ContinuousOn F (Set.univ.pi fun _ => Set.Icc (0:ℝ) 1)) : AEStronglyMeasurable F (cube N) := by
  have m : MeasurableSet (Set.univ.pi fun _ : Fin N => Set.Icc (0:ℝ) 1) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have := h.aestronglyMeasurable (μ := volume) m
  rw [cube_restrict]
  exact this.mono_measure (Measure.restrict_mono (Set.pi_mono fun _ _ => Set.Ioc_subset_Icc_self) le_rfl)

/-- One more cluster in front. -/
theorem Chain.cons (st : Stage g G k r) (hc : Fits g c) (hq : ∀ d ∈ l, d.q ≠ c.q)
    (T : Chain g G k r l) : Nonempty (Chain g G k r (c::l)) := by
  obtain ⟨t,z,h⟩ := st.moving hc
  have hu : c.u = c.a.re/‖c.a‖ := hc.peak.data.2.2.1
  have hs := hc.sign
  obtain ⟨e₁,u1,p1⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ 0 < e*gegen c.m c.g c.u := by
    rcases lt_or_gt_of_ne hs with s | s
    · exact ⟨-1,.inr rfl,by linarith⟩
    · exact ⟨1,.inl rfl,by linarith⟩
  have L1 := h.local c.m c.g (by rw [← hu]; exact hs) (e := e₁) (by rw [← hu]; exact p1)
  obtain ⟨A,B,D,Λ,δ,hA,hA',hB,hD,hΛ,hδ,hb⟩ := h.bounds
  let C : ℕ → Fin (2*c.m+size l) → ℝ → ℂ := fun i => Fin.append (fun _ => h.loop i) (T.C i)
  let Z : (Fin (2*c.m+size l) → Bool) → Fin (2*c.m+size l) → ℂ := fun σ =>
    Fin.append (fun j => saddle c.a (σ (Fin.castAdd _ j))) (T.Z (σ ∘ Fin.natAdd _))
  have cz := hc.peak.data.2.2.2
  have im := hc.peak.data.2.1
  have cn := h.ne_zero
  have conjcrit : conj c.a * deriv g (conj c.a) = (c.q:ℂ) := by
    rw [deriv_conj st.limit st.real hc.peak.data.1,← map_mul,cz,Complex.conj_ofReal]
  have curve : ∀ᶠ i in atTop, ∀ j, OneTurn (C i j) ∧ ContDiffOn ℝ 1 (C i j) (Set.Icc 0 1) ∧
      ∀ s ∈ Set.Icc (0:ℝ) 1, ‖C i j s‖ ≤ max A T.A ∧ ‖(C i j s)⁻¹‖ ≤ max B T.B := by
    filter_upwards [hb,T.curve] with i hi hj j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [C,Fin.append_left]
      exact ⟨hi.2.2.1,hi.2.2.2.1,fun s hs => ⟨(hi.2.2.2.2.1 s hs).1.trans (le_max_left _ _),
        (hi.2.2.2.2.1 s hs).2.1.trans (le_max_left _ _)⟩⟩
    · simp only [C,Fin.append_right]
      exact ⟨(hj j).1,(hj j).2.1,fun s hs => ⟨((hj j).2.2 s hs).1.trans (le_max_right _ _),
        ((hj j).2.2 s hs).2.trans (le_max_right _ _)⟩⟩
  have n1 (σ : Fin (2*c.m+size l) → Bool) (x : Fin (2*c.m+size l) → ℝ) (j) : Tendsto (fun i => (h.nodes (2*c.m) i (left (spot (Fin.append (twin t) T.side)
      (Fin.append (fun _ => h.pace) T.v) (r i) σ x)) j:ℂ)) atTop (𝓝 (saddle c.a (σ (Fin.castAdd _ j)))) := by
    simp only [spot_left]
    exact h.node_limit (σ ∘ Fin.castAdd _) (left x) j
  have n2 (σ : Fin (2*c.m+size l) → Bool) (x : Fin (2*c.m+size l) → ℝ) (j) : Tendsto (fun i => (loopNodes (T.C i) (right (spot (Fin.append (twin t) T.side)
      (Fin.append (fun _ => h.pace) T.v) (r i) σ x)) j:ℂ)) atTop (𝓝 (T.Z (σ ∘ Fin.natAdd _) j)) := by
    simp only [spot_right]
    exact T.nodes (σ ∘ Fin.natAdd _) (right x) j
  have L3 := (L1.append T.loc).mul (F := between h T) (B := ((1+max B T.B)^(2*c.m))^(size l)) (by
      filter_upwards [curve] with i hi
      refine box_strong ?_
      have co := box_continuous (C := C i) fun j => (hi j).1
      unfold between crossProduct
      refine continuousOn_finset_prod _ fun j _ => continuousOn_finset_prod _ fun j' _ => ?_
      have c1 := co (Fin.castAdd _ j')
      have c2 := co (Fin.natAdd _ j)
      simp only [C,loops_append,Fin.append_left,Fin.append_right] at c1 c2
      exact continuousOn_const.sub (c2.div c1 fun _ _ => Units.ne_zero _)) (by
      filter_upwards [curve] with i hi y hy
      have bd (j) : ‖(loopNodes (C i) y j:ℂ)‖ ≤ max A T.A ∧ ‖(loopNodes (C i) y j:ℂ)⁻¹‖ ≤ max B T.B := by
        have e : (loopNodes (C i) y j:ℂ) = C i j (y j) := (hi j).1.unit_eq (hy j)
        rw [e]; exact (hi j).2.2 _ (hy j)
      refine clusterCross_bound (fun j => ?_) (fun j => ?_)
      · have := (bd (Fin.castAdd _ j)).2
        simpa only [C,loops_append,Fin.append_left] using this
      · have := (bd (Fin.natAdd _ j)).1
        have m1 : max A T.A ≤ 1 := max_le hA'.le T.A1.le
        simpa only [C,loops_append,Fin.append_right] using this.trans m1) (by
      rintro σ ⟨s1,s2⟩
      obtain ⟨π,hπ⟩ := T.mirror _ s2
      obtain ⟨w,w0,hw⟩ := cross_positive s1 cn hπ (T.sep cz hq _)
      refine ⟨w,w0,fun x => ?_⟩
      rw [← hw]
      exact local_cross_limit (n1 σ x) (fun j => saddle_ne cn _) (n2 σ x))
  refine ⟨{
    side := Fin.append (twin t) T.side
    v := Fin.append (fun _ => h.pace) T.v
    bal := balance (Even c.m) T.bal
    e := e₁*T.e
    C := C
    Z := Z
    Φ := _
    scale := fun i => ownScale G k r c z i * T.scale i
    A := max A T.A
    B := max B T.B
    unit := ?_
    sign := ?_
    loc := L3
    A0 := lt_max_of_lt_left hA
    A1 := max_lt hA' T.A1
    B0 := lt_max_of_lt_left hB
    curve := curve
    nodes := ?_
    away := ?_
    mirror := ?_
    pos := ?_
    formula := ?_
    growth := ?_ }⟩
  · rcases u1 with x | x <;> rcases T.unit with y | y <;> rw [x,y] <;> norm_num
  · have := mul_pos p1 T.sign
    simp only [signs,List.map_cons,List.prod_cons] at this ⊢
    linarith [show e₁*T.e*(gegen c.m c.g c.u*(l.map fun c => gegen c.m c.g c.u).prod) =
      e₁*gegen c.m c.g c.u*(T.e*(l.map fun c => gegen c.m c.g c.u).prod) by ring]
  · intro σ x j
    simp only [C,loops_append]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Z,Fin.append_left]; exact n1 σ x j
    · simp only [Z,Fin.append_right]; exact n2 σ x j
  · intro σ j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Z,Fin.append_left]
      refine ⟨saddle_ne cn _,?_,c,List.mem_cons_self,?_⟩
      · cases σ (Fin.castAdd (size l) j)
        · simpa [saddle] using hc.peak.data.1
        · simpa [saddle] using hc.peak.data.1
      · cases σ (Fin.castAdd (size l) j)
        · simpa [saddle] using conjcrit
        · simpa [saddle] using cz
    · simp only [Z,Fin.append_right]
      obtain ⟨a1,a2,d,hd,a3⟩ := T.away (σ ∘ Fin.natAdd _) j
      exact ⟨a1,a2,d,List.mem_cons_of_mem _ hd,a3⟩
  · rintro σ ⟨s1,s2⟩
    obtain ⟨π,hπ⟩ := s1.mirror c.a
    obtain ⟨τ,hτ⟩ := T.mirror _ s2
    have key : ∀ j : Fin (2*c.m+size l), Z σ (pairPerm π τ j) = conj (Z σ j) := ?_
    · exact ⟨pairPerm π τ,key⟩
    intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [pairPerm_left]; simp only [Z,Fin.append_left]; exact hπ j
    · rw [pairPerm_right]; simp only [Z,Fin.append_right]; exact hτ j
  · filter_upwards [T.pos,h.grow.eventually (eventually_gt_atTop 0)] with i hi r0
    have rp : (0:ℝ) < r i := Nat.cast_pos.mpr r0
    have f0 : (0:ℝ) < ((2*c.m).factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    refine mul_pos ?_ hi
    unfold ownScale; positivity
  · filter_upwards [T.formula,h.grow.eventually (eventually_gt_atTop 0)] with i hi r0 y
    have x1 := h.exact (g₀ := c.g) hc.rows r0 (left y)
    have x2 := hi (right y)
    have fr := front_append (shuffles l) (rowsOf (k c.q i) c) (tail (fun q => k q i) l)
      (rowsOf_length (k c.q i) hc.rows) (h.nodes (2*c.m) i (left y)) (loopNodes (T.C i) (right y))
    have lp : loopNodes (C i) y = Fin.append (h.nodes (2*c.m) i (left y)) (loopNodes (T.C i) (right y)) :=
      loops_append _ _ y
    have jp : loopJac (C i) y = loopJac (fun _ => h.loop i) (left y) * loopJac (T.C i) (right y) :=
      jac_append _ _ y
    have sm : ∑ j, ((r i:ℝ):ℂ) * G i (loopNodes (C i) y j) =
        (∑ j, ((r i:ℝ):ℂ) * G i (h.nodes (2*c.m) i (left y) j)) +
          ∑ j, ((r i:ℝ):ℂ) * G i (loopNodes (T.C i) (right y) j) := by
      rw [lp]
      exact (Fin.sum_univ_add _).trans (by simp only [Fin.append_left,Fin.append_right])
    change loopJac (C i) y * (front ((univ ×ˢ shuffles l).map ⟨fun p => pairPerm p.1 p.2,
      pairPerm_injective⟩) (rowsOf (k c.q i) c ++ tail (fun q => k q i) l) (loopNodes (C i) y) *
        Complex.exp (∑ j, ((r i:ℝ):ℂ) * G i (loopNodes (C i) y j))) = _
    rw [sm,lp,jp,fr,Complex.exp_add]
    have x3 : loopJac (fun _ => h.loop i) (left y) * (front univ (rowsOf (k c.q i) c)
        (h.nodes (2*c.m) i (left y)) * Complex.exp (∑ j, ((r i:ℝ):ℂ) * G i (h.nodes (2*c.m) i (left y) j))) =
        (ownScale G k r c z i:ℂ) * h.integrand c.m c.g i (left y) := x1
    simp only [between]
    rw [Complex.ofReal_mul]
    linear_combination (loopJac (T.C i) (right y) * (front (shuffles l) (tail (fun q => k q i) l)
      (loopNodes (T.C i) (right y)) * Complex.exp (∑ j, ((r i:ℝ):ℂ) * G i (loopNodes (T.C i) (right y) j)))) *
        crossProduct (h.nodes (2*c.m) i (left y)) (loopNodes (T.C i) (right y)) * x3 +
      (ownScale G k r c z i:ℂ) * h.integrand c.m c.g i (left y) *
        crossProduct (h.nodes (2*c.m) i (left y)) (loopNodes (T.C i) (right y)) * x2
  · have g1 := (ownScale_growth h).add T.growth
    have e : total g (c::l) = 2*c.m*height g c + total g l := by simp [total]
    rw [e]
    refine g1.congr' ?_
    filter_upwards [T.pos,h.grow.eventually (eventually_gt_atTop 0)] with i hi r0
    have rp : (0:ℝ) < r i := Nat.cast_pos.mpr r0
    have f0 : (0:ℝ) < ((2*c.m).factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have o0 : 0 < ownScale G k r c z i := by unfold ownScale; positivity
    rw [Real.log_mul o0.ne' hi.ne']; ring

theorem chain_exists (st : Stage g G k r) (l : List Part) (hc : ∀ c ∈ l, Fits g c)
    (hq : l.Pairwise fun c d => d.q ≠ c.q) : Nonempty (Chain g G k r l) := by
  induction l with
  | nil => exact ⟨Chain.nil g G k r⟩
  | cons c l ih =>
    rw [List.pairwise_cons] at hq
    obtain ⟨T⟩ := ih (fun d hd => hc d (List.mem_cons_of_mem _ hd)) hq.2
    exact T.cons st (hc c List.mem_cons_self) hq.1

end SignLaws.Master
