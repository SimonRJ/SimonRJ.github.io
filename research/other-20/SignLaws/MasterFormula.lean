import SignLaws.MasterCouple

/-!
# The master formula

The size and the sign of the character of a core with several clusters of rows added below
it, and possibly a last part one, compared with the character of the core.
-/
noncomputable section
namespace SignLaws.Master
open Hopkins MeasureTheory OPAC038 Finset Filter Topology Metric
open OPAC038.AllScale OPAC038.Reduction
open scoped ComplexConjugate

variable [Palette] {γ : ℝ} {n : ℕ → ℕ} {l : List Part} {o : Bool}

/-- The length `⌊q r_*⌋` of the rows of a cluster, with `r_* = √(γ s_n)`. -/
def steps (γ : ℝ) (n : ℕ → ℕ) (i : ℕ) (q : ℝ) : ℕ := ⌊q * goal γ (pal*n i)⌋₊

/-- The rows below the core. -/
def below (γ : ℝ) (n : ℕ → ℕ) (l : List Part) (o : Bool) (i : ℕ) : List ℕ :=
  added (tail (steps γ n i) l) o

def degree (γ : ℝ) (n : ℕ → ℕ) (l : List Part) (o : Bool) (i : ℕ) : ℕ := (below γ n l o i).sum

/-- The degree, made positive for the first few indices. -/
def padded (γ : ℝ) (n : ℕ → ℕ) (l : List Part) (o : Bool) (i : ℕ) : ℕ := max 1 (degree γ n l o i)

theorem goal_large (h0 : 0 < γ) (hn : Tendsto n atTop atTop) :
    Tendsto (fun i => goal γ (pal*n i)) atTop atTop := by
  have a : Tendsto (fun i => ((pal*n i:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (pal_tendsto.comp hn)
  have rt : Tendsto (fun x : ℝ => √x) atTop atTop :=
    tendsto_atTop.mpr fun b => (eventually_ge_atTop (b^2)).mono fun _ h => Real.le_sqrt_of_sq_le h
  exact ((rt.comp (rt.comp a))).const_mul_atTop (c_pos h0)

theorem rowsOf_sum (t : ℕ) (c : Part) (h : 0 < c.m) : (rowsOf t c).sum = 2*c.m*t + c.g := by
  obtain ⟨s,hs⟩ : ∃ s, 2*c.m = s+1 := ⟨2*c.m-1,by omega⟩
  simp only [rowsOf,List.sum_cons,List.sum_replicate,smul_eq_mul,hs,Nat.add_sub_cancel]
  ring

theorem tail_sum_bound (l : List Part) (h : ∀ c ∈ l, 0 < c.m ∧ 0 < c.q) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (t : ℝ → ℕ) (x : ℝ), 1 ≤ x → (∀ q, 0 < q → (t q:ℝ) ≤ q*x) →
      ((tail t l).sum:ℝ) ≤ A*x := by
  induction l with
  | nil => exact ⟨0,le_rfl,fun t x _ _ => by simp [tail]⟩
  | cons c l ih =>
    obtain ⟨A,A0,hA⟩ := ih fun d hd => h d (List.mem_cons_of_mem _ hd)
    obtain ⟨m0,q0⟩ := h c List.mem_cons_self
    refine ⟨2*c.m*c.q+c.g+A,by positivity,fun t x hx ht => ?_⟩
    have a := hA t x hx ht
    have b := ht c.q q0
    have g0 : (c.g:ℝ) ≤ c.g*x := le_mul_of_one_le_right (Nat.cast_nonneg _) hx
    rw [tail,List.sum_append,rowsOf_sum _ _ m0]
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
    have : 2*(c.m:ℝ)*(t c.q) ≤ 2*c.m*(c.q*x) := mul_le_mul_of_nonneg_left b (by positivity)
    nlinarith

theorem steps_bound (h0 : 0 < γ) (i : ℕ) {q : ℝ} (hq : 0 < q) :
    (steps γ n i q:ℝ) ≤ q*goal γ (pal*n i) := by
  refine Nat.floor_le (mul_nonneg hq.le ?_)
  unfold goal
  exact mul_nonneg (c_pos h0).le (Real.sqrt_nonneg _)

theorem degree_bound (h0 : 0 < γ) (hn : Tendsto n atTop atTop) (hl : ∀ c ∈ l, 0 < c.m ∧ 0 < c.q)
    (o : Bool) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, (degree γ n l o i:ℝ) ≤ C*goal γ (pal*n i) := by
  obtain ⟨A,A0,hA⟩ := tail_sum_bound l hl
  refine ⟨A+1,by positivity,?_⟩
  filter_upwards [(goal_large h0 hn).eventually (eventually_ge_atTop 1)] with i hi
  have := hA (steps γ n i) _ hi fun q hq => steps_bound h0 i hq
  unfold degree below
  rw [added_sum,Nat.cast_add]
  have e : ((extra o:ℕ):ℝ) ≤ 1 := by cases o <;> simp [extra]
  nlinarith

theorem steps_top (h0 : 0 < γ) (hn : Tendsto n atTop atTop) {q : ℝ} (hq : 0 < q) :
    Tendsto (fun i => steps γ n i q) atTop atTop :=
  tendsto_nat_floor_atTop.comp ((goal_large h0 hn).const_mul_atTop hq)

theorem below_length (hl : ∀ c ∈ l, 0 < c.m) (i : ℕ) :
    (below γ n l o i).length = size l + extra o := by
  rw [below,added_length,tail_length _ hl]

theorem degree_pos (h0 : 0 < γ) (hn : Tendsto n atTop atTop) (hl : ∀ c ∈ l, 0 < c.m ∧ 0 < c.q)
    (ne : l ≠ [] ∨ o = true) : ∀ᶠ i in atTop, 1 ≤ degree γ n l o i := by
  rcases ne with ne | rfl
  · obtain ⟨c,l',rfl⟩ := List.exists_cons_of_ne_nil ne
    obtain ⟨m0,q0⟩ := hl c List.mem_cons_self
    filter_upwards [(steps_top h0 hn q0).eventually (eventually_ge_atTop 1)] with i hi
    rw [degree,below,added_sum,tail,List.sum_append,rowsOf_sum _ _ m0]
    have : 1 ≤ 2*c.m*steps γ n i c.q := by
      have := Nat.mul_le_mul (show 1 ≤ 2*c.m by omega) hi
      simpa using this
    omega
  · exact Eventually.of_forall fun i => by rw [degree,below,added_sum]; simp [extra]

theorem padded_plan (h0 : 0 < γ) (h1 : γ < 1) (hn : Tendsto n atTop atTop)
    (hl : ∀ c ∈ l, 0 < c.m ∧ 0 < c.q) (ne : l ≠ [] ∨ o = true) : Plan γ n (padded γ n l o) := by
  obtain ⟨C,C0,hC⟩ := degree_bound h0 hn hl o
  refine ⟨h0,h1,hn,fun i => le_max_left _ _,C,?_⟩
  filter_upwards [hC,degree_pos h0 hn hl ne] with i a b
  rwa [padded,max_eq_right b]

theorem steps_ratio (h0 : 0 < γ) {d : ℕ → ℕ} (h : Plan γ n d) {q : ℝ} (hq : 0 < q) :
    Tendsto (fun i => (steps γ n i q:ℝ)/rank γ n d i) atTop (𝓝 q) := by
  have gl := goal_large h0 h.grow
  have a : Tendsto (fun i => (steps γ n i q:ℝ)/goal γ (pal*n i)) atTop (𝓝 q) := by
    have := (tendsto_nat_floor_mul_div_atTop hq.le).comp gl
    exact this
  have b := a.div h.rank_ratio one_ne_zero
  rw [div_one] at b
  refine b.congr' ?_
  filter_upwards [gl.eventually (eventually_gt_atTop 0)] with i hi
  simp only [Pi.div_apply]
  exact div_div_div_cancel_right₀ hi.ne' _ _

/-- The hypotheses on the columns. -/
structure Admissible (γ : ℝ) (n : ℕ → ℕ) (l : List Part) (o : Bool) (x : ℕ → ℝ) (f : ℕ → ℕ → ℕ) :
    Prop where
  profile : ∀ i, Profile (n i) (f i)
  room : ∀ᶠ i in atTop, 2*degree γ n l o i ≤ f i 1
  usual : ∀ᶠ i in atTop, Palette.bad (n i - (degree γ n l o i-1))
    (f i - onesProfile (degree γ n l o i-1)) = false
  limit : ProfileLimit (Hopkins.stretch Limit.alpha) x n f

/-- The core, the character value of the core and the value of the whole row. -/
def coreRow (γ : ℝ) (n : ℕ → ℕ) (l : List Part) (o : Bool) (i : ℕ) : List ℕ :=
  core γ (n i - degree γ n l o i)

def coreValue (γ : ℝ) (n : ℕ → ℕ) (l : List Part) (o : Bool) (f : ℕ → ℕ → ℕ) (i : ℕ) : ℤ :=
  Character.value (n i - degree γ n l o i) (coreRow γ n l o i) (omitOnes (f i) (degree γ n l o i))

def rowValue (γ : ℝ) (n : ℕ → ℕ) (l : List Part) (o : Bool) (f : ℕ → ℕ → ℕ) (i : ℕ) : ℤ :=
  Character.value (n i) (coreRow γ n l o i ++ below γ n l o i) (f i)

theorem outer_room {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : ∃ b, 1 < b ∧ a*b^2 < 1 := by
  refine ⟨1+(1-a)/4,by linarith,?_⟩
  have : 0 < 1-a := by linarith
  nlinarith [mul_pos h0 this,mul_pos (mul_pos h0 this) this]

/-- The rough size of the exterior term. -/
theorem toll_bound {N : ℕ} {T : ℕ → List ℕ} {ρ : ℕ → ℝ} (hT : ∀ i, (T i).length = N) (hN : 0 < N)
    (hρ : Tendsto ρ atTop atTop) {C : ℝ} (hC : ∀ᶠ i in atTop, ((T i).sum:ℝ) ≤ C*ρ i) (E : ℝ) :
    ∃ D, 0 ≤ D ∧ ∀ᶠ i in atTop, toll (T i) * Real.exp (-D*ρ i) ≤ Real.exp (E*ρ i) := by
  have L0 : 0 ≤ Real.log N := Real.log_natCast_nonneg _
  let K := ((N*N:ℕ):ℝ)*Real.log 2 + C*Real.log N
  refine ⟨max 0 (K-E),le_max_left _ _,?_⟩
  filter_upwards [hC,hρ.eventually (eventually_ge_atTop 1)] with i a b
  have np : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have t0 : 0 < toll (T i) := toll_pos (by rw [hT]; exact hN)
  rw [← Real.exp_log t0,← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have e : Real.log (toll (T i)) = ((N*N:ℕ):ℝ)*Real.log 2 + ((T i).sum:ℝ)*Real.log N := by
    rw [toll,hT,Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  rw [e]
  have l2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have s1 : ((N*N:ℕ):ℝ)*Real.log 2 ≤ ((N*N:ℕ):ℝ)*Real.log 2*ρ i :=
    le_mul_of_one_le_right (by positivity) b
  have s2 : ((T i).sum:ℝ)*Real.log N ≤ C*ρ i*Real.log N := mul_le_mul_of_nonneg_right a L0
  have s3 : (K-E)*ρ i ≤ max 0 (K-E)*ρ i := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  have s4 : K*ρ i = ((N*N:ℕ):ℝ)*Real.log 2*ρ i + C*ρ i*Real.log N := by simp only [K]; ring
  linarith

/-- The comparison with a scale `P` whose logarithm is known. -/
theorem formula_scale (h0 : 0 < γ) (h1 : γ < 1) (hn : Tendsto n atTop atTop) (o : Bool)
    (ne : l ≠ [] ∨ o = true) {x : ℕ → ℝ} (fit : ∀ c ∈ l, Fits (limitPhase x γ) c)
    (hq : l.Pairwise fun c d => d.q < c.q) (hx : o = true → x 1 ≠ γ) {f : ℕ → ℕ → ℕ}
    (hf : Admissible γ n l o x f) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ 0 < e*signs l ∧ ∃ P : ℕ → ℝ,
      (∀ᶠ i in atTop, 0 < P i ∧ Outcome (coreValue γ n l o f i) (rowValue γ n l o f i)
        (e*oneSign o (x 1/γ-1)) (P i)) ∧
      Tendsto (fun i => (Real.log (P i) - (degree γ n l o i:ℝ)*Real.log (rank γ n (padded γ n l o) i))/
        rank γ n (padded γ n l o) i) atTop (𝓝 (total (limitPhase x γ) l)) := by
  have hl : ∀ c ∈ l, 0 < c.m ∧ 0 < c.q := fun c hc => ⟨(fit c hc).rows,(fit c hc).pos⟩
  have hm : ∀ c ∈ l, 0 < c.m := fun c hc => (hl c hc).1
  let d := padded γ n l o
  have pl : Plan γ n d := padded_plan h0 h1 hn hl ne
  have dp := degree_pos h0 hn hl ne
  have de : ∀ᶠ i in atTop, d i = degree γ n l o i := dp.mono fun i h => max_eq_right h
  let r := rank γ n d
  have hr : Tendsto r atTop atTop := pl.rank_top
  have rl : Tendsto (fun i => (r i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hr
  have sc : Tendsto (fun i => (r i:ℝ)^2/Hopkins.stretch Limit.alpha (n i)) atTop (𝓝 γ) := pl.scale
  -- the phases
  obtain ⟨B,b1,b2⟩ := phase_coefficient_bound (r := fun i => (r i:ℝ)) hf.limit h0 sc
  have pa := phase_analytic (r := fun i => (r i:ℝ)) hf.limit h0 sc
  have st : Stage (limitPhase x γ) (fun i => columnPhase (f i) (r i)) (fun q i => steps γ n i q) r :=
    ⟨pa.1,pa.2,phase_limit (r := fun i => (r i:ℝ)) hf.limit h0 sc,
      fun y _ => phaseSeries_conj _ y,Eventually.of_forall fun i y _ => phaseSeries_conj _ y,hr,
      fun q hq => steps_ratio h0 pl hq⟩
  obtain ⟨T⟩ := chain_exists st l fit (hq.imp fun h => ne_of_lt h)
  -- the bound for the column
  obtain ⟨C₁,hC₁⟩ := hf.limit.2
  let F := |C₁|/(γ/2)
  have F0 : 0 ≤ F := by positivity
  have bound : ∀ᶠ i in atTop, ∀ j, (f i j:ℝ)/(r i:ℝ)^2 ≤ F := by
    filter_upwards [sc.eventually_const_lt (half_lt_self h0),hr.eventually (eventually_gt_atTop 0)]
      with i a r0 j
    have rp : (0:ℝ) < (r i:ℝ)^2 := pow_pos (Nat.cast_pos.mpr r0) 2
    have s0 : 0 < Hopkins.stretch Limit.alpha (n i) := by
      by_contra q
      have := div_nonpos_of_nonneg_of_nonpos rp.le (not_lt.mp q)
      linarith
    have h2 := (hC₁ i j).trans (le_abs_self C₁)
    rw [div_le_iff₀ s0] at h2
    rw [lt_div_iff₀ s0] at a
    rw [div_le_iff₀ rp]
    calc (f i j:ℝ) ≤ |C₁| * Hopkins.stretch Limit.alpha (n i) := h2
      _ = F*(γ/2*Hopkins.stretch Limit.alpha (n i)) := by simp only [F]; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left a.le F0
  have one : Tendsto (fun i => (f i 1:ℝ)/(r i:ℝ)^2-1) atTop (𝓝 (x 1/γ-1)) := by
    have := phase_coefficient_limit (r := fun i => (r i:ℝ)) hf.limit h0 sc 1
    simpa [columnCoeff,limitCoeff] using this
  have δ0 : o = true → x 1/γ-1 ≠ 0 := by
    intro ho q
    exact hx ho ((div_eq_one_iff_eq h0.ne').mp (sub_eq_zero.mp q))
  have cl (j) : Tendsto (fun i => columnCouplingCoeff (f i) (r i) j) atTop
      (𝓝 (limitCouplingCoeff x γ j)) :=
    (phase_coefficient_limit (r := fun i => (r i:ℝ)) hf.limit h0 sc j).add_const _
  obtain ⟨C,C1,P,hP,hlog⟩ := T.rule hr F0 bound (fun i => ⟨n i,(hf.profile i).2.1⟩) cl o δ0 one
  refine ⟨T.e,T.unit,T.sign,P,?_,hlog⟩
  -- the constants of the comparison
  obtain ⟨b,hb,hab⟩ := outer_room T.A0 T.A1
  let κ := if o then |x 1/γ-1|/2 else 1
  have κ0 : 0 < κ := by
    simp only [κ]; split_ifs with ho
    · have := abs_pos.mpr (δ0 ho); positivity
    · norm_num
  obtain ⟨ε,hε,η,hη,B',hB',main⟩ := joined (N := size l) o T.A0.le hb hab F0 κ0 T.B0.le C1
  have len : 0 < size l + extra o := by
    rcases ne with ne | rfl
    · obtain ⟨c,l',rfl⟩ := List.exists_cons_of_ne_nil ne
      have := hm c List.mem_cons_self
      simp only [size]; omega
    · simp [extra]
  obtain ⟨Cd,Cd0,hCd⟩ := degree_bound h0 hn hl o
  have hdr : ∀ᶠ i in atTop, ((below γ n l o i).sum:ℝ) ≤ 2*Cd*r i := by
    filter_upwards [hCd,pl.rank_ratio.eventually_const_lt (by norm_num : (1/2:ℝ) < 1),
      (goal_large h0 hn).eventually (eventually_gt_atTop 0)] with i a q g0
    rw [lt_div_iff₀ g0] at q
    calc _ ≤ Cd*goal γ (pal*n i) := a
      _ ≤ Cd*(2*r i) := mul_le_mul_of_nonneg_left (by linarith) Cd0
      _ = _ := by ring
  obtain ⟨D,D0,hD⟩ := toll_bound (T := below γ n l o) (fun i => below_length hm i) len rl hdr
    (total (limitPhase x γ) l-1)
  have good : Good n d f := by
    refine ⟨hf.profile,?_,?_⟩
    · filter_upwards [hf.room,de] with i a b; rw [b]; exact a
    · filter_upwards [hf.usual,de] with i a b; rw [b]; exact a
  have near1 : ∀ᶠ i in atTop, o = true → κ ≤ |(f i 1:ℝ)/(r i:ℝ)^2-1| := by
    by_cases ho : o = true
    · have a0 := abs_pos.mpr (δ0 ho)
      filter_upwards [one.abs.eventually_const_lt (half_lt_self a0)] with i hi _
      simp only [κ,ho,if_true]; exact hi.le
    · exact Eventually.of_forall fun i q => absurd q ho
  have small : ∀ᶠ i in atTop, 1/(r i:ℝ) ≤ η := by
    have := (tendsto_const_nhds (x := (1:ℝ))).div_atTop rl
    exact (this.eventually_lt_const hη).mono fun _ h => h.le
  have low : ∀ᶠ i in atTop, total (limitPhase x γ) l-1 <
      (Real.log (P i) - ((below γ n l o i).sum:ℝ)*Real.log (r i))/r i :=
    hlog.eventually_const_lt (by linarith)
  filter_upwards [hP,de,dp,bound,hD,near1,small,low,core_test (D := D) pl good hε hη hB',hf.room,
    rl.eventually (eventually_ge_atTop (max 1 (4*(size l:ℝ)))),pl.half,pl.rows,
    pl.fraction.eventually_lt_const (by norm_num : (0:ℝ) < 1)]
    with i p1 di d1 bi Di ki ηi lo test ro big half rw' fr
  obtain ⟨P0,rule⟩ := p1
  have r1 : (1:ℝ) ≤ r i := (le_max_left _ _).trans big
  have rp : (0:ℝ) < r i := by linarith
  have r1' : 1 ≤ r i := by exact_mod_cast r1
  have cre : core γ (n i - d i) = coreRow γ n l o i := by rw [di]; rfl
  have rk : (coreRow γ n l o i).length = r i := by rw [← cre]; rfl
  have np : (0:ℝ) < n i := Nat.cast_pos.mpr half.2.2
  have dn : degree γ n l o i < n i := by
    rw [div_lt_one np,di] at fr; exact_mod_cast fr
  refine ⟨P0,?_⟩
  have hnl : r i ≤ n i := (core_length_le rw'.2).trans (Nat.sub_le _ _)
  have big' : toll (below γ n l o i) * Real.exp (-D * r i) ≤ P i := by
    refine Di.trans ?_
    rw [lt_div_iff₀ rp] at lo
    rw [← Real.exp_log P0]
    refine Real.exp_le_exp.mpr ?_
    have : 0 ≤ ((below γ n l o i).sum:ℝ)*Real.log (r i) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg r1)
    linarith
  have res := main (H := coreRow γ n l o i) (n := n i) (f := f i) (e := T.e*oneSign o (x 1/γ-1))
    (P := P i) (D := D) (T := tail (steps γ n i) l) (ν := cube (size l)) (S := shuffles l)
    (W := loopNodes (T.C i)) (K := loopJac (T.C i))
    (tail_length _ hm) (shuffles_nonempty l)
    (by rcases T.unit with u | u <;> rcases oneSign_unit o (x 1/γ-1) with w | w <;> rw [u,w] <;> norm_num)
    D0 d1 (by have := below_length (γ := γ) (n := n) (o := o) hm i; unfold below at this; omega) dn
    (hf.profile i) ro (by rw [rk]; exact (le_max_right _ _).trans big) (by rw [rk]; exact r1')
    (by rw [rk]; exact hnl) (by rw [rk]; exact ηi)
    ((tc_parts_weight _ _).trans (hf.profile i).2.2.le)
    (fun j _ => by rw [rk]; exact (div_le_iff₀ (by positivity)).mp (bi j))
    (by rw [rk]; exact ki) (by rw [rk]; exact big') (by rw [rk]; exact rule)
    (by
      have t := test
      unfold rows at t
      rw [cre,di] at t
      exact t)
  exact res

/-! ### The rows are partitions -/

theorem core_tall (h0 : 0 < γ) (h1 : γ < 1) (A : ℝ) :
    ∀ᶠ k in atTop, A * √(M k) ≤ coreHeight γ k := by
  have hsmall : Tendsto (fun k => 2 * |A| * (M k) ^ (-(1/3 : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/3)).comp M_large).const_mul (2 * |A|)
  have hs' : 0 < slack γ := by unfold slack; linarith
  filter_upwards [ready h0 h1, hsmall.eventually_lt_const hs'] with k hk hb
  have hp := hk.mass
  refine (mul_le_mul_of_nonneg_right (le_abs_self A) (Real.sqrt_nonneg _)).trans ?_
  rw [coreHeight, le_div_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_right hb.le (Real.sqrt_nonneg (M k))
  linarith [show |A| * √(M k) * (2 * (M k)^(-(1/3:ℝ))) = 2 * |A| * (M k)^(-(1/3:ℝ)) * √(M k) by ring]

theorem tail_order {t : ℝ → ℕ} : ∀ {l : List Part},
    (∀ c ∈ l, 1 ≤ t c.q) → (l.Pairwise fun c d => t d.q + d.g ≤ t c.q) →
    (tail t l).Pairwise (· ≥ ·) ∧ ∀ y ∈ tail t l, 0 < y := by
  intro l
  induction l with
  | nil => intro _ _; exact ⟨List.Pairwise.nil,fun y hy => absurd hy (List.not_mem_nil)⟩
  | cons c l ih =>
    intro h1 h2
    rw [List.pairwise_cons] at h2
    obtain ⟨a,b⟩ := ih (fun d hd => h1 d (List.mem_cons_of_mem _ hd)) h2.2
    have c1 := h1 c List.mem_cons_self
    have up : ∀ (l : List Part), (∀ d ∈ l, t d.q + d.g ≤ t c.q) → ∀ y ∈ tail t l, y ≤ t c.q := by
      intro l
      induction l with
      | nil => intro _ y hy; exact absurd hy (List.not_mem_nil)
      | cons d l ih' =>
        intro h y hy
        have hd := h d List.mem_cons_self
        rw [tail,List.mem_append,rowsOf,List.mem_cons] at hy
        rcases hy with (rfl | hy) | hy
        · exact hd
        · rw [List.eq_of_mem_replicate hy]; omega
        · exact ih' (fun e he => h e (List.mem_cons_of_mem _ he)) y hy
    have inr : ∀ y ∈ rowsOf (t c.q) c, t c.q ≤ y := by
      intro y hy
      rw [rowsOf,List.mem_cons] at hy
      rcases hy with rfl | hy
      · omega
      · rw [List.eq_of_mem_replicate hy]
    refine ⟨?_,?_⟩
    · rw [tail,List.pairwise_append]
      refine ⟨?_,a,fun y hy w hw => (up l h2.1 w hw).trans (inr y hy)⟩
      rw [rowsOf,List.pairwise_cons]
      refine ⟨fun y hy => ?_,List.pairwise_replicate.mpr (.inr le_rfl)⟩
      rw [List.eq_of_mem_replicate hy]; exact Nat.le_add_right _ _
    · intro y hy
      rw [tail,List.mem_append] at hy
      rcases hy with hy | hy
      · exact lt_of_lt_of_le c1 (inr y hy)
      · exact b y hy

theorem steps_apart (h0 : 0 < γ) (hn : Tendsto n atTop atTop) {p q : ℝ} (hq : 0 < q) (hpq : q < p)
    (g : ℕ) : ∀ᶠ i in atTop, steps γ n i q + g ≤ steps γ n i p := by
  filter_upwards [((goal_large h0 hn).const_mul_atTop (sub_pos.mpr hpq)).eventually
    (eventually_ge_atTop (g:ℝ)),(goal_large h0 hn).eventually (eventually_ge_atTop 0)] with i hi g0
  have a := steps_bound (n := n) h0 i hq
  unfold steps at a ⊢
  refine Nat.le_floor ?_
  push_cast
  linarith [show (p-q)*goal γ (pal*n i) = p*goal γ (pal*n i) - q*goal γ (pal*n i) by ring]

theorem parts_apart (h0 : 0 < γ) (hn : Tendsto n atTop atTop) (hl : ∀ c ∈ l, 0 < c.q)
    (hq : l.Pairwise fun c d => d.q < c.q) :
    ∀ᶠ i in atTop, l.Pairwise fun c d => steps γ n i d.q + d.g ≤ steps γ n i c.q := by
  induction l with
  | nil => exact Eventually.of_forall fun _ => List.Pairwise.nil
  | cons c l ih =>
    rw [List.pairwise_cons] at hq
    have a := ih (fun d hd => hl d (List.mem_cons_of_mem _ hd)) hq.2
    have b : ∀ᶠ i in atTop, ∀ d ∈ l, steps γ n i d.q + d.g ≤ steps γ n i c.q := by
      have : ∀ (l' : List Part), (∀ d ∈ l', 0 < d.q ∧ d.q < c.q) →
          ∀ᶠ i in atTop, ∀ d ∈ l', steps γ n i d.q + d.g ≤ steps γ n i c.q := by
        intro l'
        induction l' with
        | nil => intro _; exact Eventually.of_forall fun _ d hd => absurd hd (List.not_mem_nil)
        | cons d l' ih' =>
          intro h
          obtain ⟨h2,h3⟩ := h d List.mem_cons_self
          filter_upwards [steps_apart h0 hn h2 h3 d.g,
            ih' fun e he => h e (List.mem_cons_of_mem _ he)] with i x y e he
          rcases List.mem_cons.mp he with rfl | he
          · exact x
          · exact y e he
      exact this l fun d hd => ⟨hl d (List.mem_cons_of_mem _ hd),hq.1 d hd⟩
    filter_upwards [a,b] with i x y
    exact List.pairwise_cons.mpr ⟨y,x⟩

/-- The rows are partitions of the degree from some index on. -/
theorem row_valid (h0 : 0 < γ) (h1 : γ < 1) (hn : Tendsto n atTop atTop) (o : Bool)
    (ne : l ≠ [] ∨ o = true) (hl : ∀ c ∈ l, 0 < c.m ∧ 0 < c.q)
    (hq : l.Pairwise fun c d => d.q < c.q) :
    ∀ᶠ i in atTop, Valid (n i) (coreRow γ n l o i ++ below γ n l o i) := by
  have pl := padded_plan h0 h1 hn hl ne
  have dp := degree_pos h0 hn hl ne
  obtain ⟨Cd,Cd0,hCd⟩ := degree_bound h0 hn hl o
  have one : ∀ᶠ i in atTop, ∀ c ∈ l, 1 ≤ steps γ n i c.q := by
    have : ∀ (l' : List Part), (∀ d ∈ l', 0 < d.q) → ∀ᶠ i in atTop, ∀ d ∈ l', 1 ≤ steps γ n i d.q := by
      intro l'
      induction l' with
      | nil => intro _; exact Eventually.of_forall fun _ d hd => absurd hd (List.not_mem_nil)
      | cons d l' ih' =>
        intro h
        filter_upwards [(steps_top h0 hn (h d List.mem_cons_self)).eventually (eventually_ge_atTop 1),
          ih' fun e he => h e (List.mem_cons_of_mem _ he)] with i x y e he
        rcases List.mem_cons.mp he with rfl | he
        · exact x
        · exact y e he
    exact this l fun c hc => (hl c hc).2
  have tall := (pal_tendsto.comp pl.top).eventually (core_tall (γ := γ) h0 h1 (Cd*c γ*2))
  filter_upwards [dp,hCd,one,parts_apart h0 hn (fun c hc => (hl c hc).2) hq,tall,pl.half,pl.rows]
    with i d1 b s1 sp ta half rw'
  have de : padded γ n l o i = degree γ n l o i := max_eq_right d1
  rw [de] at half
  have un : under n (padded γ n l o) i = n i - degree γ n l o i + 1 := by rw [under,de]
  rw [Function.comp_apply,un] at ta
  rw [un] at rw'
  have hv := core_valid rw'.2
  have ht := core_parts rw'.1 rw'.2
  obtain ⟨o1,o2⟩ := tail_order (t := steps γ n i) s1 sp
  have ob : (below γ n l o i).Pairwise (· ≥ ·) ∧ ∀ y ∈ below γ n l o i, 0 < y := by
    unfold below added
    cases o
    · exact ⟨o1,o2⟩
    · simp only [if_true]
      refine ⟨List.pairwise_append.mpr ⟨o1,List.pairwise_singleton _ _,fun y hy w hw => ?_⟩,
        fun y hy => ?_⟩
      · rw [List.mem_singleton.mp hw]; exact o2 y hy
      · rcases List.mem_append.mp hy with hy | hy
        · exact o2 y hy
        · rw [List.mem_singleton.mp hy]; exact one_pos
  refine ⟨?_,List.pairwise_append.mpr ⟨hv.2.1,ob.1,fun y hy w hw => ?_⟩,fun y hy => ?_⟩
  · rw [List.sum_append]
    change (core γ (n i - degree γ n l o i)).sum + degree γ n l o i = n i
    rw [hv.1]; exact Nat.sub_add_cancel half.1
  · have w1 : w ≤ degree γ n l o i := List.le_sum_of_mem hw
    have w2 : (w:ℝ) ≤ Cd*goal γ (pal*n i) := (Nat.cast_le.mpr w1).trans b
    have w3 : √(M (pal*n i)) ≤ 2*√(M (pal*(n i - degree γ n l o i + 1))) := by
      have hh := half.2.1
      rw [un] at hh
      set u := n i - degree γ n l o i + 1
      have e1 : ((pal*n i:ℕ):ℝ) ≤ 4*((pal*u:ℕ):ℝ) := by
        have : pal*n i ≤ 4*(pal*u) := by nlinarith [Nat.mul_le_mul_left pal hh]
        exact_mod_cast this
      have e2 : M (pal*n i) ≤ 4*M (pal*u) := by
        unfold M
        have : √(4*((pal*u:ℕ):ℝ)) = 2*√((pal*u:ℕ):ℝ) := by
          rw [Real.sqrt_mul (by norm_num),show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]
        have q := Real.sqrt_le_sqrt e1
        rw [this] at q
        linarith [Real.sqrt_nonneg ((pal*u:ℕ):ℝ)]
      have : √(4*M (pal*u)) = 2*√(M (pal*u)) := by
        rw [Real.sqrt_mul (by norm_num),show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]
      rw [← this]; exact Real.sqrt_le_sqrt e2
    have w4 := ht y hy
    have w5 : Cd*goal γ (pal*n i) ≤ Cd*c γ*2*√(M (pal*(n i - degree γ n l o i + 1))) := by
      unfold goal
      have := mul_le_mul_of_nonneg_left w3 (mul_nonneg Cd0 (c_pos h0).le)
      linarith
    exact Nat.cast_le.mp (w2.trans (w5.trans (ta.trans w4)))
  · rcases List.mem_append.mp hy with hy | hy
    · exact hv.2.2 y hy
    · exact ob.2 y hy

/-! ### The statement -/

theorem unit_sign {u : ℝ} (hu : u = 1 ∨ u = -1) {y : ℤ} (h : 0 < u*(y:ℝ)) :
    SignType.sign y = SignType.sign u := by
  rcases hu with rfl | rfl
  · have : 0 < y := by rw [one_mul] at h; exact_mod_cast h
    rw [sign_pos this,sign_pos one_pos]
  · have : y < 0 := by
      have : (y:ℝ) < 0 := by linarith
      exact_mod_cast this
    rw [sign_neg this,sign_neg (by norm_num : (-1:ℝ) < 0)]

/-- **The master formula.** Let `0 < γ < 1`, let `q₁ > … > q_p > 0`, and add to the core of ratio
`γ` below its rows `2 m_j` rows of length `⌊q_j r_*⌋` for every `j`, the first of them longer by
`g_j`, and possibly a last part one. Let the scaled multiplicities of admissible columns converge
to `x`, and let there be an admissible path with saddle `a_j` for the limit phase and every
`q_j`. If no Gegenbauer value vanishes, and `x₁ ≠ γ` when there is a last part one, then the
rows are partitions, the value of the core is positive, the sign of the value of the row is the
product of the signs of the Gegenbauer values and of `x₁ - γ`, and the logarithm of the size is
given by the heights of the paths. -/
theorem master_formula (h0 : 0 < γ) (h1 : γ < 1) (hn : Tendsto n atTop atTop) (o : Bool)
    (ne : l ≠ [] ∨ o = true) {x : ℕ → ℝ} (fit : ∀ c ∈ l, Fits (limitPhase x γ) c)
    (hq : l.Pairwise fun c d => d.q < c.q) (hx : o = true → x 1 ≠ γ) {f : ℕ → ℕ → ℕ}
    (hf : Admissible γ n l o x f) :
    (∀ᶠ i in atTop, Valid (n i) (coreRow γ n l o i ++ below γ n l o i)) ∧
    (∀ᶠ i in atTop, 0 < coreValue γ n l o f i) ∧
    (∀ᶠ i in atTop, SignType.sign (rowValue γ n l o f i) =
      (if o then SignType.sign (x 1 - γ) else 1) *
        (l.map fun c => SignType.sign (gegen c.m c.g c.u)).prod) ∧
    Tendsto (fun i => 1/goal γ (pal*n i) * Real.log (|(rowValue γ n l o f i:ℝ)| /
        (goal γ (pal*n i)^degree γ n l o i * (coreValue γ n l o f i:ℝ)))) atTop
      (𝓝 (2*(l.map fun c => (c.m:ℝ)*height (limitPhase x γ) c).sum)) := by
  have hl : ∀ c ∈ l, 0 < c.m ∧ 0 < c.q := fun c hc => ⟨(fit c hc).rows,(fit c hc).pos⟩
  obtain ⟨e,eu,es,P,hP,lim⟩ := formula_scale h0 h1 hn o ne fit hq hx hf
  have pl := padded_plan (l := l) (o := o) h0 h1 hn hl ne
  refine ⟨row_valid h0 h1 hn o ne hl hq,?_,?_,?_⟩
  · filter_upwards [hP] with i hi
    exact_mod_cast hi.2.1
  · have sg : SignType.sign e = (l.map fun c => SignType.sign (gegen c.m c.g c.u)).prod := by
      have a : SignType.sign (signs l) = (l.map fun c => SignType.sign (gegen c.m c.g c.u)).prod := by
        unfold signs
        have := map_list_prod (signHom (α := ℝ)) (l.map fun c => gegen c.m c.g c.u)
        rw [List.map_map] at this
        exact this
      rw [← a]
      rcases eu with rfl | rfl
      · rw [one_mul] at es; rw [sign_pos es,sign_pos one_pos]
      · have : signs l < 0 := by linarith
        rw [sign_neg this,sign_neg (by norm_num : (-1:ℝ) < 0)]
    have so : SignType.sign (oneSign o (x 1/γ-1)) = if o then SignType.sign (x 1 - γ) else 1 := by
      cases o
      · simp [oneSign]
      · have d : x 1/γ-1 = (x 1-γ)/γ := by field_simp
        simp only [oneSign,if_true]
        rcases lt_or_gt_of_ne (hx rfl) with s | s
        · have : ¬ 0 < x 1/γ-1 := by
            rw [d,not_lt]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) h0.le
          rw [if_neg this,sign_neg (by linarith : x 1-γ < 0),sign_neg (by norm_num : (-1:ℝ) < 0)]
        · have : 0 < x 1/γ-1 := by rw [d]; exact div_pos (by linarith) h0
          rw [if_pos this,sign_pos (by linarith : 0 < x 1-γ),sign_pos one_pos]
    filter_upwards [hP] with i hi
    have u : e*oneSign o (x 1/γ-1) = 1 ∨ e*oneSign o (x 1/γ-1) = -1 := by
      rcases eu with p | p <;> rcases oneSign_unit o (x 1/γ-1) with w | w <;> rw [p,w] <;> norm_num
    rw [unit_sign u hi.2.2.1,sign_mul,sg,so,mul_comm]
  · let r := rank γ n (padded γ n l o)
    let R := fun i => goal γ (pal*n i)
    have hR : Tendsto R atTop atTop := goal_large h0 hn
    have rr : Tendsto (fun i => (r i:ℝ)/R i) atTop (𝓝 1) := pl.rank_ratio
    obtain ⟨Cd,Cd0,hCd⟩ := degree_bound h0 hn hl o
    have lr : Tendsto (fun i => Real.log ((r i:ℝ)/R i)) atTop (𝓝 0) := by
      have := (Real.continuousAt_log one_ne_zero).tendsto.comp rr
      simpa using this
    have t2 : Tendsto (fun i => (degree γ n l o i:ℝ)/R i * Real.log ((r i:ℝ)/R i)) atTop (𝓝 0) := by
      have z := lr.abs.const_mul Cd
      rw [abs_zero,mul_zero] at z
      refine squeeze_zero_norm' ?_ z
      filter_upwards [hCd,hR.eventually (eventually_gt_atTop 0)] with i a R0
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) R0.le),div_le_iff₀ R0]
      exact a
    have t3 : Tendsto (fun i => Real.log (|(rowValue γ n l o f i:ℝ)| /
        (P i*(coreValue γ n l o f i:ℝ)))/R i) atTop (𝓝 0) := by
      have z := (tendsto_const_nhds (x := Real.log 9)).div_atTop hR
      refine squeeze_zero_norm' ?_ z
      filter_upwards [hP,hR.eventually (eventually_gt_atTop 0)] with i hi R0
      obtain ⟨P0,X0,-,a,b⟩ := hi
      have PX : 0 < P i*(coreValue γ n l o f i:ℝ) := mul_pos P0 X0
      rw [Real.norm_eq_abs,abs_div,abs_of_pos R0]
      refine div_le_div_of_nonneg_right ?_ R0.le
      have q1 : 1/9 ≤ |(rowValue γ n l o f i:ℝ)|/(P i*(coreValue γ n l o f i:ℝ)) := by
        rw [le_div_iff₀ PX]; linarith
      have q2 : |(rowValue γ n l o f i:ℝ)|/(P i*(coreValue γ n l o f i:ℝ)) ≤ 9 := by
        rw [div_le_iff₀ PX]; linarith
      rw [abs_le]
      constructor
      · have := Real.log_le_log (by norm_num) q1
        rwa [one_div,Real.log_inv] at this
      · exact Real.log_le_log (by linarith) q2
    have all := ((lim.mul rr).add t2).add t3
    have et : total (limitPhase x γ) l*1+0+0 =
        2*(l.map fun c => (c.m:ℝ)*height (limitPhase x γ) c).sum := by
      rw [mul_one,add_zero,add_zero,total,← List.sum_map_mul_left]
      simp only [mul_assoc]
    rw [et] at all
    refine all.congr' ?_
    filter_upwards [hP,hR.eventually (eventually_gt_atTop 0),
      pl.rank_top.eventually (eventually_gt_atTop 0)] with i hi R0 r0
    obtain ⟨P0,X0,y0,a,b⟩ := hi
    have rp : (0:ℝ) < r i := Nat.cast_pos.mpr r0
    have Y0 : 0 < |(rowValue γ n l o f i:ℝ)| := by
      refine abs_pos.mpr fun q => ?_
      rw [q,mul_zero] at y0; exact lt_irrefl _ y0
    have R0' : 0 < goal γ (pal*n i) := R0
    rw [Real.log_div Y0.ne' (mul_pos P0 X0).ne',Real.log_mul P0.ne' X0.ne',Real.log_div rp.ne' R0.ne',
      Real.log_div Y0.ne' (mul_pos (pow_pos R0' _) X0).ne',Real.log_mul (pow_pos R0' _).ne' X0.ne',
      Real.log_pow]
    change (Real.log (P i) - (degree γ n l o i:ℝ)*Real.log (r i))/(r i)*((r i:ℝ)/R i) + _ + _ =
      1/R i*(Real.log |(rowValue γ n l o f i:ℝ)| - ((degree γ n l o i:ℝ)*Real.log (R i) + _))
    field_simp
    ring

end SignLaws.Master
