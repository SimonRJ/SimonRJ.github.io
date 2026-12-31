import SignLaws.FixGauss

/-!
# The shares of the signs on several short cycles

The sign of the value on several cycles is asymptotically the sign of a product of jointly normal
variables, one for every even cycle.
-/
noncomputable section
open Finset Filter Topology MeasureTheory
open scoped Real RealInnerProductSpace Classical
namespace SignLaws.Fix
open SignLaws.Long OPAC038 OPAC038.Singletons OPAC038.Tilt OPAC038.Tilt.ExactDegree

/-! ### Shares -/

/-- The share of the bead sets with a property. -/
def sh (n : ℕ) (A : Finset ℕ → Prop) : ℝ := (((beads n n).filter A).card:ℝ)/(beads n n).card

theorem sh_eq (n : ℕ) (A : Finset ℕ → Prop) [DecidablePred A] :
    sh n A = (((beads n n).filter A).card:ℝ)/(beads n n).card := by unfold sh; congr!

theorem sh_nonneg (n : ℕ) (A : Finset ℕ → Prop) : 0 ≤ sh n A := by unfold sh; positivity

theorem sh_mono {n : ℕ} {A A' : Finset ℕ → Prop} (h : ∀ B, A B → A' B) : sh n A ≤ sh n A' := by
  unfold sh
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card (monotone_filter_right _ h)) (Nat.cast_nonneg _)

theorem sh_or (n : ℕ) (A A' : Finset ℕ → Prop) : sh n (fun B => A B ∨ A' B) ≤ sh n A + sh n A' := by
  rw [sh_eq,sh_eq,sh_eq,← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have : (beads n n).filter (fun B => A B ∨ A' B) ⊆ (beads n n).filter A ∪ (beads n n).filter A' := fun B hB => by
    simp only [mem_union,mem_filter] at hB ⊢; tauto
  exact_mod_cast (card_le_card this).trans (card_union_le _ _)

theorem sh_false (n : ℕ) : sh n (fun _ => False) = 0 := by unfold sh; simp

theorem beads_pos (n : ℕ) : 0 < (beads n n).card := by
  rw [beads_count le_rfl]
  have h := OPAC038.Limit.total_eq n
  haveI : Finite (ConjClasses (Equiv.Perm (Fin n))) := Quotient.finite _
  have : 0 < Nat.card (ConjClasses (Equiv.Perm (Fin n))) := Nat.card_pos
  first | omega | (rw [← h]; exact this) | (rw [h] at this; exact this)

theorem sh_not (n : ℕ) (A : Finset ℕ → Prop) : sh n (fun B => ¬ A B) = 1 - sh n A := by
  rw [sh_eq,sh_eq]
  have h := filter_card_add_filter_neg_card_eq_card (s:=beads n n) A
  have p : (0:ℝ) < (beads n n).card := by exact_mod_cast beads_pos n
  have : (((beads n n).filter A).card:ℝ)+((beads n n).filter fun B => ¬ A B).card = (beads n n).card := by
    rw [← h]; push_cast; rfl
  rw [eq_sub_iff_add_eq,← add_div,add_comm,this,div_self p.ne']

/-- Properties that hold with a share that tends to one. -/
def Pr : Filter (ℕ×Finset ℕ) := Filter.comk
  (fun s => Tendsto (fun n => sh n fun B => (n,B) ∈ s) atTop (𝓝 0))
  (by simpa using (tendsto_const_nhds.congr fun n => (sh_false n).symm))
  (fun _ ht _ hs => squeeze_zero (fun _ => sh_nonneg _ _) (fun _ => sh_mono fun _ h => hs h) ht)
  (fun _ hs _ ht => by
    have := hs.add ht
    rw [add_zero] at this
    exact squeeze_zero (fun _ => sh_nonneg _ _) (fun n => sh_or n _ _) this)

theorem mem_Pr {A : Set (ℕ×Finset ℕ)} : A ∈ Pr ↔ Tendsto (fun n => sh n fun B => (n,B) ∉ A) atTop (𝓝 0) :=
  Filter.mem_comk

theorem fst_Pr : Tendsto Prod.fst Pr atTop := by
  rw [tendsto_atTop]
  intro b
  change {a : ℕ×Finset ℕ | b ≤ a.1} ∈ Pr
  rw [mem_Pr]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop b] with n hn
  rw [← sh_false n]
  congr 1
  funext B
  simp [hn]

/-! ### Linear statistics -/

theorem st_smul (c : ℝ) (g : Polynomial ℝ) (n : ℕ) (B : Finset ℕ) : st (Polynomial.C c*g) n B = c*st g n B := by
  unfold st dev
  rw [mul_sub,mul_sum,mul_sum]
  congr 1 <;> refine sum_congr rfl fun i _ => ?_ <;>
    simp only [Polynomial.eval_mul,Polynomial.eval_C] <;> ring

theorem st_sum {ι : Type*} (S : Finset ι) (f : ι → Polynomial ℝ) (n : ℕ) (B : Finset ℕ) :
    st (∑ k ∈ S, f k) n B = ∑ k ∈ S, st (f k) n B := by
  unfold st dev
  rw [sum_sub_distrib]
  congr 1
  · rw [sum_comm]; refine sum_congr rfl fun i _ => ?_
    beta_reduce; rw [Polynomial.eval_finset_sum,sum_div]
  · rw [sum_comm]; refine sum_congr rfl fun i _ => ?_
    beta_reduce; rw [Polynomial.eval_finset_sum,sum_div,mul_sum]

theorem Va_smul (c : ℝ) (g : Polynomial ℝ) : Va (Polynomial.C c*g) = c^2*Va g := by
  unfold Va
  have e1 : (Polynomial.C c*g)^2 = Polynomial.C (c^2)*g^2 := by rw [mul_pow,Polynomial.C_pow]
  have e2 : Polynomial.X*(Polynomial.C c*g) = Polynomial.C c*(Polynomial.X*g) := by ring
  rw [e1,e2,Ew_C,Ew_C,Ew_C]; ring

/-- Linear statistics are bounded up to a small share. -/
theorem tight (g : Polynomial ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ K : ℝ, ∀ᶠ n in atTop,
    sh n (fun B => K < |st g n B|) < ε := by
  let v : NNReal := ⟨Va g,Va_nonneg g⟩
  let μ := ProbabilityTheory.gaussianReal 0 v
  have h : ∀ t : ℝ, Tendsto (fun n => av (beads n n) fun B => Complex.exp ((⟪st g n B,t⟫:ℝ)*Complex.I)) atTop
      (𝓝 (charFun μ t)) := fun t => by
    have c := clt (Polynomial.C t*g)
    rw [ProbabilityTheory.charFun_gaussianReal]
    have e : Complex.exp ((-(Va (Polynomial.C t*g))/2:ℝ)) =
        Complex.exp (t*(0:ℝ)*Complex.I-(v:ℝ)*t^2/2) := by
      rw [Va_smul]; congr 1; change _ = _-((Va g:ℝ):ℂ)*t^2/2; push_cast; ring
    rw [e] at c
    refine c.congr fun n => ?_
    unfold av
    congr 1
    refine sum_congr rfl fun B _ => ?_
    rw [st_smul]; simp
  have m : Tendsto (fun K : ℕ => (μ (Metric.ball 0 (K:ℝ))).toReal) atTop (𝓝 1) := by
    have t := tendsto_measure_iUnion_atTop (μ:=μ) (s:=fun K : ℕ => Metric.ball (0:ℝ) K)
      fun a b h => Metric.ball_subset_ball (by exact_mod_cast h)
    rw [Metric.iUnion_ball_nat,measure_univ] at t
    have := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp t
    simpa using this
  obtain ⟨K,hK⟩ := (m.eventually_const_lt (show 1-ε < 1 by linarith)).exists
  refine ⟨K,?_⟩
  filter_upwards [open_share h Metric.isOpen_ball hK] with n hn
  have a : sh n (fun B => K < |st g n B|) ≤ sh n (fun B => ¬ st g n B ∈ Metric.ball (0:ℝ) K) :=
    sh_mono fun B hB hb => by
      rw [mem_ball_zero_iff,Real.norm_eq_abs] at hb; linarith
  rw [sh_not] at a
  have : 1-ε < sh n (fun B => st g n B ∈ Metric.ball (0:ℝ) K) := by
    unfold sh; convert hn
  linarith

theorem tight_all (g : ℕ → Polynomial ℝ) (L : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ K : ℝ, ∀ᶠ n in atTop,
    sh n (fun B => ∃ l < L, K < |st (g l) n B|) < ε := by
  induction L generalizing ε with
  | zero => exact ⟨0,Eventually.of_forall fun n => by simpa [sh] using hε⟩
  | succ L ih =>
    obtain ⟨K,hK⟩ := ih (half_pos hε)
    obtain ⟨M,hM⟩ := tight (g L) (half_pos hε)
    refine ⟨max K M,?_⟩
    filter_upwards [hK,hM] with n h1 h2
    refine lt_of_le_of_lt ((sh_mono fun B h => ?_).trans (sh_or n (fun B => ∃ l < L, K < |st (g l) n B|)
      fun B => M < |st (g L) n B|)) (by linarith)
    obtain ⟨l,hl,h⟩ := h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hl with a|a
    · exact Or.inl ⟨l,a,(le_max_left _ _).trans_lt h⟩
    · subst a; exact Or.inr ((le_max_right _ _).trans_lt h)

theorem small_Pr (g : Polynomial ℝ) : Tendsto (fun a : ℕ×Finset ℕ => st g a.1 a.2/√(LS a.1)) Pr (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  change {a : ℕ×Finset ℕ | _} ∈ Pr
  rw [mem_Pr,Metric.tendsto_nhds]
  intro η hη
  obtain ⟨K,hK⟩ := tight g hη
  have s := sqrt_top.comp LS_top
  filter_upwards [hK,s.eventually_gt_atTop (K/ε),s.eventually_gt_atTop 0] with n h1 h2 h3
  simp only [Function.comp] at h2 h3
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (sh_nonneg _ _)]
  refine lt_of_le_of_lt (sh_mono fun B h => ?_) h1
  simp only [Set.mem_setOf_eq,Real.dist_eq,sub_zero,not_lt] at h
  rw [abs_div,abs_of_pos h3,le_div_iff₀ h3] at h
  rw [div_lt_iff₀ hε] at h2
  linarith

/-! ### The power sums -/

/-- The power sums of the sites, measured from the vacuum. -/
def ps (a : ℕ×Finset ℕ) (l : ℕ) : ℝ := ∑ i ∈ a.2, site a.1 i^l - ∑ i ∈ range a.1, site a.1 i^l

/-- The scale. -/
def sc (a : ℕ×Finset ℕ) : ℝ := √(Shape.al*LS a.1)

theorem ps_eq {n : ℕ} (hn : 0 < n) (B : Finset ℕ) (l : ℕ) :
    ps (n,B) l = me n (LS n) l + (LS n:ℝ)^l*√(LS n)*st (Polynomial.X^l) n B := by
  have L0 : (0:ℝ) < LS n := by exact_mod_cast length_positive hn
  have r0 := Real.sqrt_pos.mpr L0
  have e : (LS n:ℝ)^l*√(LS n)*st (Polynomial.X^l) n B =
      ∑ i ∈ B, site n i^l - ∑ i ∈ range (2*n), occ n (LS n) i*site n i^l := by
    unfold st dev
    rw [mul_sub,mul_sum,mul_sum]
    congr 1 <;> refine sum_congr rfl fun i _ => ?_ <;>
      simp only [Polynomial.eval_pow,Polynomial.eval_X,div_pow] <;> field_simp
  rw [e]; unfold ps me; ring

/-- The scaled power sums of even index are linear statistics. -/
def ge (l : ℕ) : Polynomial ℝ := Polynomial.C (1/(Shape.al^l*√Shape.al))*Polynomial.X^l

theorem ps_even {n : ℕ} (hn : 0 < n) (B : Finset ℕ) {l : ℕ} (hl : Even l) :
    ps (n,B) l/sc (n,B)^(2*l+1) = st (ge l) n B := by
  have L0 : (0:ℝ) < LS n := by exact_mod_cast length_positive hn
  have r0 := Real.sqrt_pos.mpr L0
  have a := Shape.al_pos
  have a0 := Real.sqrt_pos.mpr a
  have s : sc (n,B)^(2*l+1) = (Shape.al^l*√Shape.al)*((LS n:ℝ)^l*√(LS n)) := by
    unfold sc
    rw [pow_succ,pow_mul,Real.sq_sqrt (by positivity),mul_pow,Real.sqrt_mul a.le]; ring
  rw [ps_eq hn,me_even hl,s]
  unfold ge
  rw [st_smul]
  field_simp; ring

theorem ps_odd {l : ℕ} (hl : Odd l) :
    Tendsto (fun a => ps a l/sc a^(2*l+2)) Pr (𝓝 (Shape.mom (l+1))) := by
  have a0 := Shape.al_pos
  have m := ((me_limit hl LS_top LS_ratio).comp fst_Pr).div_const (Shape.al^(l+1))
  rw [mul_div_cancel_left₀ _ (by positivity)] at m
  have s := (small_Pr (Polynomial.X^l)).div_const (Shape.al^(l+1))
  rw [zero_div] at s
  have t := m.add s
  rw [add_zero] at t
  refine t.congr' ?_
  filter_upwards [fst_Pr.eventually_gt_atTop 0] with a hn
  obtain ⟨n,B⟩ := a
  have hn : 0 < n := hn
  have L0 : (0:ℝ) < LS n := by exact_mod_cast length_positive hn
  have r0 := Real.sqrt_pos.mpr L0
  have sq : √(LS n:ℝ)*√(LS n:ℝ) = LS n := Real.mul_self_sqrt L0.le
  have e : sc (n,B)^(2*l+2) = Shape.al^(l+1)*(LS n:ℝ)^(l+1) := by
    unfold sc
    rw [show 2*l+2 = 2*(l+1) by ring,pow_mul,Real.sq_sqrt (by positivity),mul_pow]
  rw [ps_eq hn,e]
  simp only [Function.comp]
  have : (LS n:ℝ)^(l+1) = (LS n:ℝ)^l*√(LS n)*√(LS n) := by rw [mul_assoc,sq,pow_succ]
  rw [this]
  field_simp; ring

theorem lf_st {n : ℕ} (hn : 0 < n) (B : Finset ℕ) (k : ℕ) :
    lf k (k+1) (fun l => ps (n,B) l/sc (n,B)^(2*l+1)) = st (Qp k) n B := by
  unfold lf Qp
  rw [st_sum]
  refine sum_congr rfl fun l _ => ?_
  split_ifs with h
  · beta_reduce; rw [ps_even hn B h.1,Nat.add_sub_cancel]
    unfold ge
    rw [st_smul,st_smul]; ring
  · unfold st dev; simp

/-- Up to a small share all power sums are of the right size. -/
def Wk (L : ℕ) (K : ℝ) : Set (ℕ×Finset ℕ) := {a | ∀ l ≤ L, |st (ge l) a.1 a.2| ≤ K}

theorem good (L : ℕ) (K : ℝ) : Good (Pr ⊓ 𝓟 (Wk L K)) ps sc L K where
  big := by
    refine Tendsto.mono_left ?_ inf_le_left
    exact (sqrt_top.comp (LS_top.const_mul_atTop Shape.al_pos)).comp fst_Pr
  odd l _ hl := (ps_odd hl).mono_left inf_le_left
  even l hl he _ := by
    have h1 : ∀ᶠ a in Pr ⊓ 𝓟 (Wk L K), 0 < a.1 :=
      (fst_Pr.eventually_gt_atTop 0).filter_mono inf_le_left
    have h2 : ∀ᶠ a in Pr ⊓ 𝓟 (Wk L K), a ∈ Wk L K := mem_inf_of_right (mem_principal_self _)
    filter_upwards [h1,h2] with a h3 h4
    obtain ⟨n,B⟩ := a
    rw [ps_even h3 B he]; exact h4 l hl

/-- The value on the cycle type `ρ`, up to a positive factor. -/
def tv (ρ : List ℕ) (a : ℕ×Finset ℕ) : ℝ := ev (ps a) (pol ρ)

/-- The approximating product. -/
def ap (ρ : List ℕ) (n : ℕ) (B : Finset ℕ) : ℝ :=
  (ρ.map fun k => if Even k then st (Qp k) n B else Shape.cum (k+1)).prod

theorem approx (ρ : List ℕ) (h0 : ∀ k ∈ ρ, 0 < k) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, sh n (fun B => ¬ |tv ρ (n,B)/sc (n,B)^(wr ρ) - ap ρ n B| < δ) < ε := by
  obtain ⟨L,hL⟩ := pol_limit ρ h0
  obtain ⟨K,hK⟩ := tight_all ge (L+1) (half_pos hε)
  have good := good L K
  have z : ∀ᶠ a in Pr ⊓ 𝓟 (Wk L K), ps a 0 = 0 := by
    have : ∀ᶠ a : ℕ×Finset ℕ in Pr, a.2.card = a.1 := by
      change {a : ℕ×Finset ℕ | _} ∈ Pr
      rw [mem_Pr]
      refine tendsto_const_nhds.congr fun n => ?_
      rw [sh_eq]
      have : (beads n n).filter (fun B => (n,B) ∉ {a : ℕ×Finset ℕ | a.2.card = a.1}) = ∅ :=
        filter_eq_empty_iff.mpr fun B hB h => h (mem_beads.mp hB).1
      rw [this]; simp
    filter_upwards [this.filter_mono inf_le_left] with a ha
    unfold ps; simp [ha]
  have t := hL _ _ ps sc L K le_rfl good z
  have t := (Metric.tendsto_nhds.mp t) δ hδ
  have t : {a : ℕ×Finset ℕ | a ∈ Wk L K → _} ∈ Pr := mem_inf_principal.mp t
  rw [mem_Pr] at t
  filter_upwards [hK,t.eventually_lt_const (half_pos hε),eventually_gt_atTop 0] with n h1 h2 h3
  refine lt_of_le_of_lt ((sh_mono fun B h => ?_).trans (sh_or n _ _)) (add_lt_add h1 h2 |>.trans_eq (add_halves ε))
  by_cases w : (n,B) ∈ Wk L K
  · refine Or.inr fun q => h ?_
    have q := q w
    rw [Real.dist_eq,sub_zero] at q
    refine lt_of_eq_of_lt ?_ q
    congr 2
    unfold ap
    congr 1
    refine List.map_congr_left fun k _ => ?_
    unfold fac
    rw [lf_st h3]
  · refine Or.inl ?_
    unfold Wk at w
    simp only [Set.mem_setOf_eq,not_forall,not_le] at w
    obtain ⟨l,hl,w⟩ := w
    exact ⟨l,Nat.lt_succ_of_le hl,w⟩

/-! ### The limit law -/

/-- The even parts. -/
def ep (ρ : List ℕ) : Finset ℕ := ρ.toFinset.filter Even

theorem split_prod (ρ : List ℕ) (h0 : ∀ k ∈ ρ, 0 < k) : ∃ c : ℝ, 0 < c ∧ ∀ x : ℕ → ℝ,
    (ρ.map fun k => if Even k then x k else Shape.cum (k+1)).prod = c*((ρ.filter fun k => decide (Even k)).map x).prod := by
  induction ρ with
  | nil => exact ⟨1,one_pos,fun x => by simp⟩
  | cons k ρ ih =>
    obtain ⟨c,c0,hc⟩ := ih fun k hk => h0 k (List.mem_cons_of_mem _ hk)
    by_cases e : Even k
    · refine ⟨c,c0,fun x => ?_⟩
      rw [List.map_cons,List.prod_cons,hc,if_pos e,List.filter_cons_of_pos (by simpa using e),
        List.map_cons,List.prod_cons]; ring
    · have o := Nat.not_even_iff_odd.mp e
      refine ⟨Shape.cum (k+1)*c,mul_pos (Shape.cum_even o.add_one (by have := h0 k List.mem_cons_self; omega)) c0,
        fun x => ?_⟩
      rw [List.map_cons,List.prod_cons,hc,if_neg e,List.filter_cons_of_neg (by simpa using e)]; ring

section Law
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → ℝ}
  {S : Finset ℕ}

/-- The random vector. -/
def ve (G : ℕ → Ω → ℝ) (S : Finset ℕ) (ω : Ω) : EuclideanSpace ℝ S := (EuclideanSpace.measurableEquiv S).symm
  fun k => G k ω

theorem ve_meas (h : ∀ k ∈ S, Measurable (G k)) : Measurable (ve G S) :=
  (EuclideanSpace.measurableEquiv S).symm.measurable.comp (measurable_pi_lambda _ fun k => h k k.2)

/-- The coordinates as a function on the natural numbers. -/
def ex (S : Finset ℕ) (t : EuclideanSpace ℝ S) (k : ℕ) : ℝ := if h : k ∈ S then t ⟨k,h⟩ else 0

omit [MeasurableSpace Ω] in
theorem ve_inner (H : ℕ → Ω → ℝ) (S : Finset ℕ) (t : EuclideanSpace ℝ S) (ω : Ω) :
    (⟪ve H S ω,t⟫:ℝ) = ∑ k ∈ S, ex S t k*H k ω := by
  rw [PiLp.inner_apply,← sum_coe_sort S]
  refine sum_congr rfl fun k _ => ?_
  simp only [ex,dif_pos k.2]
  rfl

/-- The product as a function of the vector. -/
def fe (ρ : List ℕ) (x : EuclideanSpace ℝ (ep ρ)) : ℝ :=
  (ρ.map fun k => if Even k then ex (ep ρ) x k else Shape.cum (k+1)).prod

theorem fe_cont (ρ : List ℕ) : Continuous (fe ρ) := by
  refine continuous_list_prod _ fun k _ => ?_
  unfold ex
  split_ifs with e h
  · exact continuous_apply (⟨k,h⟩ : ep ρ)
  · exact continuous_const
  · exact continuous_const

omit [MeasurableSpace Ω] in
theorem fe_ve (ρ : List ℕ) (H : ℕ → Ω → ℝ) (θ : Ω) : fe ρ (ve H (ep ρ) θ) =
    (ρ.map fun k => if Even k then H k θ else Shape.cum (k+1)).prod := by
  unfold fe
  congr 1
  refine List.map_congr_left fun k hk => ?_
  split_ifs with e
  · have h : k ∈ ep ρ := mem_filter.mpr ⟨List.mem_toFinset.mpr hk,e⟩
    unfold ex; rw [dif_pos h]; rfl
  · rfl

omit [IsProbabilityMeasure P] in
theorem ve_law (J : Joint P G S) (t : EuclideanSpace ℝ S) :
    Tendsto (fun n => av (beads n n) fun B => Complex.exp
      ((⟪ve (fun k B => st (Qp k) n B) S B,t⟫:ℝ)*Complex.I)) atTop (𝓝 (charFun (P.map (ve G S)) t)) := by
  let u : ℕ → ℝ := ex S t
  have c := clt (lc S u)
  rw [Va_lc] at c
  have e : charFun (P.map (ve G S)) t = Complex.exp ((-(∑ k ∈ S, ∑ l ∈ S, u k*u l*cov k l)/2:ℝ)) := by
    rw [charFun_apply,integral_map (ve_meas J.1).aemeasurable
      (by fun_prop : Continuous fun x : EuclideanSpace ℝ S => Complex.exp ((⟪x,t⟫:ℝ)*Complex.I)).aestronglyMeasurable]
    simp_rw [ve_inner G S t]
    rw [J.2 u]; push_cast; rfl
  rw [e]
  refine c.congr fun n => ?_
  unfold av
  congr 1
  refine sum_congr rfl fun B _ => ?_
  beta_reduce
  rw [ve_inner]
  unfold lc
  rw [st_sum]
  simp_rw [st_smul]
  rfl

/-- A single variable vanishes with probability zero. -/
theorem zero_null (J : Joint P G S) {k : ℕ} (hk : k ∈ S) (e : Even k) (k0 : k ≠ 0) : P {ω | G k ω = 0} = 0 := by
  let v : NNReal := ⟨cov k k,(cov_pos e k0).le⟩
  have v0 : v ≠ 0 := fun h => (cov_pos e k0).ne' (congrArg NNReal.toReal h)
  have m := J.1 k hk
  haveI : IsProbabilityMeasure (P.map (G k)) := isProbabilityMeasure_map m.aemeasurable
  have law : P.map (G k) = ProbabilityTheory.gaussianReal 0 v := by
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [ProbabilityTheory.charFun_gaussianReal,charFun_apply_real,integral_map m.aemeasurable
      (by fun_prop : Continuous fun x : ℝ => Complex.exp (t*x*Complex.I)).aestronglyMeasurable]
    have j := J.2 fun l => if l = k then t else 0
    simp only [ite_mul,zero_mul,sum_ite_eq',if_pos hk,mul_ite,mul_zero] at j
    refine Eq.trans ?_ (j.trans ?_)
    · refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      beta_reduce; congr 1; push_cast; ring
    · rw [Complex.ofReal_exp]; congr 1; change _ = _-((cov k k:ℝ):ℂ)*t^2/2; push_cast; ring
  have : P {ω | G k ω = 0} = P.map (G k) {0} := by
    rw [Measure.map_apply m (measurableSet_singleton 0)]; rfl
  rw [this,law]
  exact ProbabilityTheory.gaussianReal_absolutelyContinuous 0 v0 (measure_singleton 0)

/-- The product of the variables of the even cycles. -/
def evp (ρ : List ℕ) (G : ℕ → Ω → ℝ) (ω : Ω) : ℝ := ((ρ.filter fun k => decide (Even k)).map fun k => G k ω).prod

theorem evp_null (ρ : List ℕ) (h0 : ∀ k ∈ ρ, 0 < k) (J : Joint P G (ep ρ)) : P {ω | evp ρ G ω = 0} = 0 := by
  have sub : {ω | evp ρ G ω = 0} ⊆ ⋃ k ∈ ep ρ, {ω | G k ω = 0} := fun ω h => by
    have h : ((ρ.filter fun k => decide (Even k)).map fun k => G k ω).prod = 0 := h
    rw [List.prod_eq_zero_iff,List.mem_map] at h
    obtain ⟨k,hk,z⟩ := h
    have hk := List.mem_filter.mp hk
    exact Set.mem_biUnion (mem_filter.mpr ⟨List.mem_toFinset.mpr hk.1,by simpa using hk.2⟩) z
  refine measure_mono_null sub ((measure_biUnion_null_iff (ep ρ).countable_toSet).mpr fun k hk => ?_)
  have hk' := mem_filter.mp hk
  exact zero_null J hk hk'.2 (h0 k (List.mem_toFinset.mp hk'.1)).ne'

omit [IsProbabilityMeasure P] in
theorem evp_meas (ρ : List ℕ) (J : Joint P G (ep ρ)) : Measurable (evp ρ G) := by
  have : ∀ k ∈ (ρ.filter fun k => decide (Even k)), Measurable (G k) := fun k hk => J.1 k (by
    have hk := List.mem_filter.mp hk
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr hk.1,by simpa using hk.2⟩)
  unfold evp
  revert this
  generalize (ρ.filter fun k => decide (Even k)) = σ
  intro this
  induction σ with
  | nil => simp
  | cons k σ ih =>
    simp only [List.map_cons,List.prod_cons]
    exact (this k List.mem_cons_self).mul (ih fun l hl => this l (List.mem_cons_of_mem _ hl))

/-- The lower bound for one sign. -/
theorem lower (ρ : List ℕ) (h0 : ∀ k ∈ ρ, 0 < k) (J : Joint P G (ep ρ)) (s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (P {ω | 0 < s*evp ρ G ω}).toReal - ε < sh n fun B => 0 < s*tv ρ (n,B) := by
  obtain ⟨c,c0,hc⟩ := split_prod ρ h0
  let f := fe ρ
  have fc : Continuous f := fe_cont ρ
  have mv := ve_meas J.1
  haveI : IsProbabilityMeasure (P.map (ve G (ep ρ))) := isProbabilityMeasure_map mv.aemeasurable
  let U (j : ℕ) : Set (EuclideanSpace ℝ (ep ρ)) := {x | 1/((j:ℝ)+1) < s*f x}
  have Uo (j : ℕ) : IsOpen (U j) := isOpen_lt continuous_const (continuous_const.mul fc)
  have lim : Tendsto (fun j => (P.map (ve G (ep ρ)) (U j)).toReal) atTop (𝓝 (P {ω | 0 < s*evp ρ G ω}).toReal) := by
    have mono : Monotone fun j => ve G (ep ρ) ⁻¹' U j := fun a b hab ω h => by
      have h : 1/((a:ℝ)+1) < _ := h
      exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hab)) h
    have t := tendsto_measure_iUnion_atTop (μ:=P) mono
    have un : ⋃ j, ve G (ep ρ) ⁻¹' U j = {ω | 0 < s*evp ρ G ω} := by
      ext ω
      simp only [Set.mem_iUnion,Set.mem_preimage,Set.mem_setOf_eq,U,f,fe_ve,hc]
      constructor
      · rintro ⟨j,h⟩
        have h : 0 < s*(c*evp ρ G ω) := lt_trans (by positivity : (0:ℝ) < 1/((j:ℝ)+1)) h
        rw [mul_left_comm] at h
        exact (mul_pos_iff_of_pos_left c0).mp h
      · intro h
        have h : 0 < s*(c*evp ρ G ω) := by rw [mul_left_comm]; positivity
        exact exists_nat_one_div_lt h
    rw [un] at t
    refine ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp t).congr fun j => ?_
    simp only [Function.comp]
    rw [Measure.map_apply mv (Uo j).measurableSet]
  obtain ⟨j,hj⟩ := (lim.eventually_const_lt (show (P {ω | 0 < s*evp ρ G ω}).toReal - ε/2 < _ by linarith)).exists
  have j0 : (0:ℝ) < 1/((j:ℝ)+1) := by positivity
  filter_upwards [open_share (ve_law J) (Uo j) hj,approx ρ h0 (δ:=1/((j:ℝ)+1)/(|s|+1)) (by positivity) (half_pos hε),
    eventually_gt_atTop 0] with n h1 h2 h3
  have h1 : (P {ω | 0 < s*evp ρ G ω}).toReal - ε/2 < sh n (fun B => ve (fun k B => st (Qp k) n B) (ep ρ) B ∈ U j) := by unfold sh; convert h1
  have key : sh n (fun B => ve (fun k B => st (Qp k) n B) (ep ρ) B ∈ U j) ≤
      sh n (fun B => 0 < s*tv ρ (n,B)) +
      sh n (fun B => ¬ |tv ρ (n,B)/sc (n,B)^(wr ρ) - ap ρ n B| < 1/((j:ℝ)+1)/(|s|+1)) := by
    refine (sh_mono fun B h => ?_).trans (sh_or n _ _)
    by_cases w : |tv ρ (n,B)/sc (n,B)^(wr ρ) - ap ρ n B| < 1/((j:ℝ)+1)/(|s|+1)
    · refine Or.inl ?_
      have h : 1/((j:ℝ)+1) < s*f _ := h
      simp only [f] at h
      rw [fe_ve] at h
      change 1/((j:ℝ)+1) < s*ap ρ n B at h
      have L0 : (0:ℝ) < LS n := by exact_mod_cast length_positive h3
      have sp : 0 < sc (n,B)^(wr ρ) := zpow_pos (Real.sqrt_pos.mpr (mul_pos Shape.al_pos L0)) _
      have d : |s*(tv ρ (n,B)/sc (n,B)^(wr ρ)) - s*ap ρ n B| < 1/((j:ℝ)+1) := by
        rw [← mul_sub,abs_mul]
        rw [lt_div_iff₀ (by positivity)] at w
        nlinarith [abs_nonneg (tv ρ (n,B)/sc (n,B)^(wr ρ) - ap ρ n B),abs_nonneg s]
      have : 0 < s*(tv ρ (n,B)/sc (n,B)^(wr ρ)) := by linarith [(abs_lt.mp d).1]
      rw [← mul_div_assoc] at this
      exact (div_pos_iff_of_pos_right sp).mp this
    · exact Or.inr w
  linarith

/-- **The shares of the signs.** -/
theorem shares (ρ : List ℕ) (h0 : ∀ k ∈ ρ, 0 < k) (J : Joint P G (ep ρ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, |sh n (fun B => 0 < tv ρ (n,B)) - (1-(P {ω | evp ρ G ω < 0}).toReal)| < ε ∧
      |sh n (fun B => tv ρ (n,B) < 0) - (P {ω | evp ρ G ω < 0}).toReal| < ε ∧
      sh n (fun B => tv ρ (n,B) = 0) < ε := by
  have a := lower ρ h0 J 1 (half_pos hε)
  have b := lower ρ h0 J (-1) (half_pos hε)
  simp only [one_mul,neg_mul,one_mul,neg_pos] at a b
  have m := evp_meas ρ J
  have tot : (P {ω | 0 < evp ρ G ω}).toReal = 1-(P {ω | evp ρ G ω < 0}).toReal := by
    have c : {ω | evp ρ G ω < 0}ᶜ = {ω | 0 < evp ρ G ω} ∪ {ω | evp ρ G ω = 0} := by
      ext ω; simp only [Set.mem_compl_iff,Set.mem_setOf_eq,Set.mem_union,not_lt]
      rw [le_iff_lt_or_eq]; simp only [eq_comm]
    have d := measureReal_compl (μ:=P) (s:={ω | evp ρ G ω < 0}) (m measurableSet_Iio)
    rw [measureReal_univ_eq_one,c] at d
    rw [← Measure.real,← Measure.real,← d]
    unfold Measure.real
    congr 1
    refine le_antisymm (measure_mono Set.subset_union_left) ((measure_union_le _ _).trans ?_)
    rw [evp_null ρ h0 J,add_zero]
  filter_upwards [a,b] with n h1 h2
  have s1 : sh n (fun B => tv ρ (n,B) < 0) + sh n (fun B => tv ρ (n,B) = 0) ≤ 1 - sh n (fun B => 0 < tv ρ (n,B)) := by
    rw [← sh_not]
    refine le_trans (le_of_eq ?_) (sh_mono (A:=fun B => tv ρ (n,B) < 0 ∨ tv ρ (n,B) = 0) fun B hB => by rcases hB with h|h <;> linarith)
    rw [sh_eq,sh_eq,sh_eq,← add_div,← Nat.cast_add,← card_union_of_disjoint (disjoint_filter.mpr fun B _ h h' => by linarith)]
    congr 3
    ext B; simp only [mem_union,mem_filter]; tauto
  have z := sh_nonneg n (fun B => tv ρ (n,B) = 0)
  rw [tot] at h1
  refine ⟨?_,?_,by linarith⟩ <;> rw [abs_lt] <;> constructor <;> linarith

end Law

end SignLaws.Fix
