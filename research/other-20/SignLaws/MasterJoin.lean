import SignLaws.MasterCore

/-!
# The two sides together

The core estimate and the estimate for the added nodes give the sign of the character
value, and its size up to fixed factors in terms of the value at the core.
-/
noncomputable section
namespace SignLaws.Master
open Hopkins MeasureTheory OPAC038 Finset Filter Topology UnitAddTorus
attribute [local instance] Real.fact_zero_lt_one
attribute [local instance] circleMeasure circleProb

theorem inner_nil {d : ℕ} (n : ℕ) (f : ℕ → ℕ) (z : Fin d → ℂˣ) :
    inner [] n f z = corePowers n f z := by
  have hv : CoreMoments (coreMeasure 0) (coreNodes (d := 0) (fun _ => 1)) (fun _ => 1) :=
    core_moments _
  rw [inner_zero (N := 0) (T := []) rfl n f z hv]
  have e (w : Fin 0 → ℂˣ) : (1:ℂ) * (targetProduct [] w * weylProduct w *
      (crossProduct z w * sums n f z w)) = corePowers n f z := by
    simp [targetProduct,weylProduct,crossProduct,sums,tracePower,corePowers]
  simp only [e]
  have h := hv.integral 0
  simp only [Pi.zero_apply,zpow_zero,prod_const_one,mul_one,if_true] at h
  have c : (∫ _ : CoreTorus 0, corePowers n f z ∂coreMeasure 0) =
      corePowers n f z * ∫ _ : CoreTorus 0, (1:ℂ) ∂coreMeasure 0 := by
    rw [← integral_const_mul]; simp only [mul_one]
  rw [c,h,mul_one]

theorem weight_threshold {C Q : ℝ} (hC : 1 ≤ C) (hQ : 0 ≤ Q) :
    ∃ η > 0, ∀ (r : ℕ) (H : ℝ), 1/(r:ℝ) ≤ η → H ≤ η →
      Q*(H + 1/r) ≤ 1 ∧ 56*(Q*(H + 1/r))*C ≤ 1 := by
  have hc : 0 < C := zero_lt_one.trans_le hC
  let η := 1 / (112*(Q+1)*C)
  have hp : 0 < η := by unfold η; positivity
  refine ⟨η,hp,?_⟩
  intro r H hr hH
  have h₁ := mul_le_mul_of_nonneg_left (add_le_add hH hr) hQ
  have h₂ : 112*(Q+1)*C*η = 1 := by unfold η; field_simp
  constructor
  · have h₃ := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ (Q+1)*η)
    linarith only [h₁,h₂,h₃,hp,show 0 ≤ Q*η by positivity]
  · linarith only [h₂,mul_le_mul_of_nonneg_right h₁ hc.le,show 0 ≤ C*η by positivity]

theorem weight_bound {C Q H : ℝ} (hC : 1 ≤ C) (hQ : 0 ≤ Q)
    (hH : 0 ≤ H) {r : ℕ} (hr : 1 ≤ r) :
    C * Real.exp (Q*(H + 1/r)) ≤ tcWeight (C+Q) H := by
  have hc : C ≤ Real.exp C := by linarith only [Real.add_one_le_exp C]
  apply (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans
  rw [← Real.exp_add,tcWeight,Real.exp_le_exp]
  have h₁ := one_div_le_one_div_of_le zero_lt_one (Nat.one_le_cast.mpr hr : (1:ℝ) ≤ r)
  linarith only [mul_le_mul_of_nonneg_left h₁ hQ,
    mul_nonneg (zero_le_one.trans hC) hH]

/-- The value at the core, the sign and the size. -/
def Outcome (X Y e P : ℝ) : Prop := 0 < X ∧ 0 < e*Y ∧ P*X/9 ≤ |Y| ∧ |Y| ≤ 4*(P*X)

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem outcome {U V : Ω → ℂ} {S : Set Ω} {e P X Y : ℝ} (he : e = 1 ∨ e = -1) (hP : 0 < P)
    (hu : Integrable U μ) (hv : Integrable V μ) (h : Margin μ U V S e P)
    (hx : (∫ x, U x ∂μ) = (X:ℂ)) (hy : (∫ x, V x ∂μ) = (Y:ℂ))
    (out : (∫ x in Sᶜ, ‖U x‖ ∂μ) ≤ (∫ x in S, ‖U x‖ ∂μ)/8) : Outcome X Y e P := by
  obtain ⟨hS,hM,main,h1,h2⟩ := h
  let M := ∫ x in S, ‖U x‖ ∂μ
  let u := ∫ x in S, U x ∂μ
  have ur : (∫ x in S, (U x).re ∂μ) = u.re := integral_re hu.integrableOn
  rw [ur] at main
  have un : ‖u‖ ≤ M := norm_integral_le_integral_norm _
  have ux : ‖(X:ℂ) - u‖ ≤ M/8 := by
    rw [← hx,← integral_add_compl hS hu,add_sub_cancel_left]
    exact (norm_integral_le_integral_norm _).trans out
  have uy : ‖(Y:ℂ) - ((e*P:ℝ):ℂ)*u‖ ≤ 3*(P*M)/8 := by
    have a : (Y:ℂ) - ((e*P:ℝ):ℂ)*u = (∫ x in S, (V x - ((e*P:ℝ):ℂ)*U x) ∂μ) + ∫ x in Sᶜ, V x ∂μ := by
      rw [integral_sub hv.integrableOn (hu.integrableOn.const_mul _),integral_const_mul,
        ← hy,← integral_add_compl hS hv]
      ring
    rw [a]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_integral_le_integral_norm _).trans h1)
      ((norm_integral_le_integral_norm _).trans h2)).trans_eq ?_)
    ring
  have rx := (Complex.abs_re_le_norm _).trans ux
  rw [Complex.sub_re,Complex.ofReal_re] at rx
  have ry := (Complex.abs_re_le_norm _).trans uy
  rw [Complex.sub_re,Complex.ofReal_re,Complex.re_ofReal_mul] at ry
  have uM := (Complex.re_le_norm u).trans un
  change M/2 ≤ u.re at main
  change 0 < M at hM
  have bx := abs_le.mp rx
  have PM : 0 < P*M := mul_pos hP hM
  have m1 := mul_le_mul_of_nonneg_left main hP.le
  have m2 := mul_le_mul_of_nonneg_left uM hP.le
  have x1 : 3*M/8 ≤ X := by linarith
  have x2 : X ≤ 9*M/8 := by linarith
  have p1 := mul_le_mul_of_nonneg_left x1 hP.le
  have p2 := mul_le_mul_of_nonneg_left x2 hP.le
  have sq : |Y| = |e*Y| := by rcases he with rfl | rfl <;> simp
  have key : |e*Y - P*u.re| ≤ 3*(P*M)/8 := by
    have : |e*Y-P*u.re| = |Y-e*P*u.re| := by
      rcases he with rfl | rfl
      · ring_nf
      · rw [← abs_neg]; ring_nf
    rwa [this]
  have k := abs_le.mp key
  have pos : P*M/8 ≤ e*Y := by linarith
  refine ⟨by linarith,by linarith,?_,?_⟩
  · rw [sq]
    exact le_trans (by linarith) (le_abs_self _)
  · rw [sq,abs_of_pos (by linarith : 0 < e*Y)]
    linarith
end

variable {N : ℕ}

theorem joined {a A b F κ C : ℝ} (o : Bool) (ha : 0 ≤ a) (hb : 1 < b) (hab : a*b^2 < 1) (hF : 0 ≤ F)
    (hκ : 0 < κ) (hA : 0 ≤ A) (hC : 1 ≤ C) :
    ∃ ε > 0, ∃ η > 0, ∃ B > 0, ∀ {H : List ℕ} {n : ℕ} {f : ℕ → ℕ} {e P D : ℝ} {T : List ℕ}
      {Υ : Type} [MeasurableSpace Υ] {ν : Measure Υ} [SFinite ν]
      {S : Finset (Equiv.Perm (Fin N))} {W : Υ → Fin N → ℂˣ} {K : Υ → ℂ},
      let d := (added T o).sum
      T.length = N → S.Nonempty → (e = 1 ∨ e = -1) → 0 ≤ D →
      1 ≤ d → 0 < (added T o).length → d < n → Profile n f → 2*d ≤ f 1 →
      4*(N:ℝ) ≤ (H.length:ℝ) → 1 ≤ H.length → H.length ≤ n → 1/(H.length:ℝ) ≤ η →
      (∑ k ∈ Finset.range n, f (k+1)) ≤ n →
      (∀ k, 1 ≤ k → (f k:ℝ) ≤ F*(H.length:ℝ)^2) →
      (o = true → κ ≤ |(f 1:ℝ)/(H.length:ℝ)^2-1|) →
      toll (added T o) * Real.exp (-D * H.length) ≤ P →
      TailRule ν S T o f H.length a A C e P W K →
      CoreTest ⟨H,0,0⟩ (lift d) n (pad f d (full d)) ε η B D →
      Outcome (Character.value (n-d) H (omitOnes f d)) (Character.value n (H++added T o) f) e P := by
  let Q := totalCost N a A b F κ
  have hQ : 0 ≤ Q := totalCost_nonneg ha hb.le hF hκ hA
  obtain ⟨ε,hε,hε'⟩ := tc_near_core hb
  obtain ⟨η,hη,hη'⟩ := weight_threshold hC hQ
  refine ⟨ε,hε,η,hη,C+Q,by linarith,?_⟩
  intro H n f e P D T Υ _ ν _ S W K d hl hS he hD hd hT hdn hf hroom hN hr hrn hsmall hsum hbound hκ'
    hp htail hcore
  let A₀ : Layout := ⟨H,0,0⟩
  let L := lift d
  let g := pad f d (full d)
  obtain ⟨k1,k2,k3⟩ := full_ends hd
  have hn : 0 < n := by omega
  have toll0 := toll_pos hT
  have hP : 0 < P := (mul_pos toll0 (Real.exp_pos _)).trans_le hp
  obtain ⟨Z,J,G₀,G,E,R,hz,hS',hG,hsub,hM,hmain,hgood,hcenter,hα,hmid,hi,h₁,hR,hint,hfar⟩ := hcore
  have nz (k : ℕ) (hk : f k ≠ 0) : g k ≠ 0 := (pad_zero (by omega) k).mpr hk
  have rd (x) (hx : x ∈ G) : TraceReady n f b (E x) (Z x) := by
    obtain ⟨c,t1,t2,t3,t4,t5,t6⟩ := hε' (by exact hr) (hgood x hx)
    exact ⟨c,t1,t2,t3,t4,fun k a b h => t5 k a b (nz k h),fun k a b h => t6 k a b (nz k h)⟩
  have hnear (x) (hx : x ∈ G) :=
    near (A₀ := A₀) hS o hl hn (show d ≤ f 1 by omega) (by omega) ha hb.le hab hF hκ hA hP hr hN hf.2.1
      hbound hκ' htail (rd x hx) (J x)
  let U := fun x => J x * symCore A₀ L n g (Z x)
  let V := fun x => J x * (coreWeyl A₀ (Z x) * inner (added T o) n f (Z x))
  have eU (x) : U x = J x * (coreWeyl A₀ (Z x) * corePowers n (omitOnes f d) (Z x)) := by
    unfold U
    rw [symCore_eq_coreWeyl]
    change J x * (_ * corePowers n (omitOnes (pad f d (full d)) (full d)) _) = _
    rw [omit_pad]
  have iU : Integrable U (coreMeasure H.length) := symCore_integrable A₀ L n hn g hz
  have ex := extraction A₀ (added T o) n hn f hr hz
  let M := ∫ x in G₀, ‖U x‖ ∂coreMeasure H.length
  have wpos (x) (hx : x ∈ G) : 0 ≤ E x := (hgood x hx).nonneg
  have fac : 1 ≤ farFactor H.length n (full d) := by
    unfold farFactor
    have a1 : (1:ℝ) ≤ Real.exp 24 := Real.one_le_exp (by norm_num)
    have a2 : (1:ℝ) ≤ 2^28 := by norm_num
    have a3 : (1:ℝ) ≤ (n:ℝ)*(2*H.length+8) := by
      have : (1:ℝ) ≤ n := by exact_mod_cast hn
      have : (0:ℝ) ≤ H.length := Nat.cast_nonneg _
      nlinarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a1 a2) (one_le_pow₀ a3)
  let Θ := fun x => ‖J x‖ * farSharp A₀ L n g (R x) (Z x)
  have Θ0 : 0 ≤ ∫ x in Gᶜ, Θ x ∂coreMeasure H.length :=
    setIntegral_nonneg hG.compl fun x hx => mul_nonneg (norm_nonneg _)
      (tc_pattern_sharp_nonneg A₀ L n g (R x) (Z x) (hR x hx))
  have mar : Margin (coreMeasure H.length) U V G₀ e P := by
    refine tc_abstract iU ex.1 hS' hG hsub hP hM hmain hα ?_ ?_ hmid ?_
    · intro x hx
      have h := hη' _ _ hsmall (hcenter x hx)
      have := (hnear x (hsub hx)).2 h.1 h.2
      rwa [← eU] at this
    · intro x hx
      have hw := weight_bound hC hQ (wpos x hx.1) hr
      have := (hnear x hx.1).1
      rw [← eU] at this
      exact this.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hw hP.le) (norm_nonneg _))
    · have q : (∫ x in Gᶜ, ‖V x‖ ∂coreMeasure H.length) ≤
          ∫ x in Gᶜ, (toll (added T o) * farFactor H.length n (full d)) * Θ x ∂coreMeasure H.length := by
        refine setIntegral_mono_on ex.1.norm.integrableOn (hint.const_mul _) hG.compl fun x hx => ?_
        unfold V Θ
        rw [norm_mul]
        have : ‖coreWeyl A₀ (Z x) * inner (added T o) n f (Z x)‖ ≤ toll (added T o) *
            (farFactor H.length n (full d) * farSharp A₀ L n g (R x) (Z x)) := far A₀ (added T o) L n hn f (R x) (Z x) hT hr hrn hsum (by omega) (hd.trans k1) k1
          (hi x hx) (h₁ x hx) (fun k a b h => hR x hx k a b (by
            change 0 < omitOnes (pad f d (full d)) (full d) k
            rwa [omit_pad]))
        exact (mul_le_mul_of_nonneg_left this (norm_nonneg _)).trans_eq (by ring)
      rw [integral_const_mul,mul_assoc] at q
      refine q.trans ((mul_le_mul_of_nonneg_left hfar toll0.le).trans ?_)
      have := mul_le_mul_of_nonneg_right hp hM.le
      change toll (added T o) * (Real.exp (-D*H.length) * M/16) ≤ P*M/16
      change toll (added T o) * Real.exp (-D*H.length) * M ≤ P*M at this
      linarith
  have valX : (∫ x, U x ∂coreMeasure H.length) =
      ((Character.value (n-d) H (omitOnes f d) : ℝ):ℂ) := by
    have h := (extraction A₀ [] (n-d) (by omega) (omitOnes f d) hr hz).2
    have p : Profile (n-d) (omitOnes f d) := by
      have : omitOnes f d = f - onesProfile d := by
        funext k
        by_cases h : k = 1
        · subst h; simp [omitOnes,onesProfile]
        · simp [omitOnes,onesProfile,h]
      rw [this]
      exact profile_sub_ones hf (by omega)
    have c (z : Fin H.length → ℂˣ) : corePowers n (omitOnes f d) z = corePowers (n-d) (omitOnes f d) z := by
      unfold corePowers
      symm
      refine prod_subset (range_subset.mpr (Nat.sub_le _ _)) fun k hk hk' => ?_
      rw [mem_range] at hk hk'
      rw [p.2.1 _ (by omega),pow_zero]
    simp only [List.append_nil] at h
    simp only [inner_nil] at h
    push_cast
    rw [← h]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [eU,c])
  have valY : (∫ x, V x ∂coreMeasure H.length) =
      ((Character.value n (H++added T o) f : ℝ):ℂ) := by
    push_cast; exact ex.2
  refine outcome he hP iU ex.1 mar valX valY ?_
  have had : Disjoint (G \ G₀) Gᶜ := Set.disjoint_iff.mpr fun x hx => hx.2 hx.1.1
  have heq : G₀ᶜ = (G \ G₀) ∪ Gᶜ := by
    ext x
    exact ⟨fun h => (em (x ∈ G)).elim (fun hx => Or.inl ⟨hx,h⟩) Or.inr,
      fun h => h.elim (fun hx => hx.2) (fun hx h => hx (hsub h))⟩
  rw [heq,setIntegral_union had hG.compl iU.norm.integrableOn iU.norm.integrableOn]
  have p1 : (∫ x in G \ G₀, ‖U x‖ ∂coreMeasure H.length) ≤ M/16 := by
    refine le_trans ?_ hmid
    refine setIntegral_mono_on iU.norm.integrableOn hα (hG.diff hS') fun x hx => ?_
    refine le_mul_of_one_le_left (norm_nonneg _) ?_
    exact Real.one_le_exp (mul_nonneg (by linarith) (by linarith [wpos x hx.1]))
  have p2 : (∫ x in Gᶜ, ‖U x‖ ∂coreMeasure H.length) ≤ M/16 := by
    have s1 : (∫ x in Gᶜ, ‖U x‖ ∂coreMeasure H.length) ≤ ∫ x in Gᶜ, Θ x ∂coreMeasure H.length := by
      refine setIntegral_mono_on iU.norm.integrableOn hint hG.compl fun x hx => ?_
      unfold U
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (tc_pattern_core_bound A₀ L n g (R x) (Z x) k3 (hR x hx))
        (norm_nonneg _)
    refine s1.trans ((le_mul_of_one_le_left Θ0 fac).trans (hfar.trans ?_))
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    refine mul_le_of_le_one_left hM.le ?_
    rw [Real.exp_le_one_iff]
    have : (0:ℝ) ≤ H.length := Nat.cast_nonneg _
    nlinarith
  change _ ≤ M/8
  linarith

end SignLaws.Master
