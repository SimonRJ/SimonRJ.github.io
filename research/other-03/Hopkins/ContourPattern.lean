import Hopkins.CoreContour
import Hopkins.TCFinish
import Hopkins.Contour.AllPatterns

/-!
# The core pattern estimate

The contour data of a Section 2 row and a typical column give the pattern
test for the core. The low power sums of the density are already replaced
by their majorants there, and the penalty of every pattern is explicit.
-/
noncomputable section
namespace Hopkins
open Filter Finset MeasureTheory OPAC038 OPAC038.EqualBlock OPAC038.Reflection OPAC038.Torus
open OPAC038.Singletons OPAC038.AllScale UnitAddTorus
attribute [local instance] Real.fact_zero_lt_one
attribute [local instance] circleMeasure circleProb

theorem target_append (H : List ℕ) (k : ℕ) {i : ℕ} (hi : i < H.length) :
    Character.target (H ++ [k]) i = Character.target H i := by
  simp only [Character.target,List.getElem?_append_left hi]

theorem reverseAll_core {ks H : List ℕ} : reverseAll 0 ks = reverseAll 0 ks := rfl

theorem high_core {r : ℕ} (ρ : Radii) (x : T r) (g : ℕ → ℕ) (n : ℕ) (hn : 0 < n) :
    Torus.S ρ 1 x ^ (g 1 - 1) * Torus.highProduct ρ g (n-1) x =
      corePowers n (Contour.reduced g) (radiusNodes ρ x) := by
  have h (l : ℕ) : Torus.highProduct ρ g l x =
      ∏ k ∈ range l, tracePower (radiusNodes ρ x) (k+2) ^ g (k+2) := by
    induction l with
    | zero => simp [Torus.highProduct]
    | succ l ih => rw [Torus.highProduct,ih,prod_range_succ,torus_trace,mul_comm]
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  rw [corePowers,prod_range_succ',Nat.add_sub_cancel,h,mul_comm]
  congr 1
  · rw [show (1:ℤ) = ((1:ℕ):ℤ) from rfl,torus_trace]
    simp [Contour.reduced]

/-- The contour density is the symmetrised core density times the mass. -/
theorem density_core (A : Layout) (L n u : ℕ) (f g : ℕ → ℕ) (ks : List ℕ)
    (hr : Contour.Runs ks A.H) (sorted : A.H.Pairwise (· ≥ ·)) (hu : 0 < u) (hn : u ≤ n)
    (hg : ∀ k, u < k → g k = 0)
    (hf : ∀ k, 1 ≤ k → omitOnes f (tailDegree A.first A.second L) k = Contour.reduced g k)
    (ρ : Radii) (x : T A.H.length) (J : ℂ) :
    Contour.coreDensity ρ x u (A.H ++ [1]) ks g J =
      (EqualBlock.mass ks:ℂ) * (J * symCore A L n f (radiusNodes ρ x)) := by
  have m : mon ρ (Character.target (A.H ++ [1])) x = mon ρ (Character.target A.H) x := by
    unfold mon
    exact prod_congr rfl fun i _ => by rw [target_append _ _ i.isLt]
  have e := torus_core A ks hr sorted ρ x
  have p : corePowers n (omitOnes f (tailDegree A.first A.second L)) (radiusNodes ρ x) =
      corePowers u (Contour.reduced g) (radiusNodes ρ x) := by
    unfold corePowers
    rw [← prod_subset (range_subset.mpr hn) (fun k hk hk' => by
      rw [mem_range] at hk hk'
      rw [hf _ (by omega),Contour.reduced,hg _ (by omega)]
      split <;> simp)]
    exact prod_congr rfl fun k _ => by rw [hf _ (by omega)]
  rw [Contour.coreDensity,m,symCore_eq_coreWeyl,p,← high_core ρ x g u hu,polynomial]
  linear_combination (Torus.S ρ 1 x ^ (g 1 - 1) * Torus.highProduct ρ g (u-1) x * J) * e

theorem moments_core {r : ℕ} (D : OPAC038.Torus.Iterated.Stage.Param (T r) r) :
    CoreMoments (coreMeasure r) (fun x => radiusNodes (D.radius x) (D.angle x)) D.jac := by
  have key (v : Fin r → ℤ) : ∃ e : Character.Exp, (∀ i : Fin r, e i = -(v i)) := by
    refine ⟨fun k => if h : k < r then -(v ⟨k,h⟩) else 0,fun i => ?_⟩
    simp
  have pt (v : Fin r → ℤ) (e : Character.Exp) (he : ∀ i : Fin r, e i = -(v i)) (x : T r) :
      D.jac x * ∏ i, (radiusNodes (D.radius x) (D.angle x) i:ℂ)^v i =
        mon (D.radius x) e (D.angle x) * D.jac x := by
    rw [mul_comm,mon]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    rw [radiusNodes_zpow,he i,neg_neg]
  constructor
  · intro v
    obtain ⟨e,he⟩ := key v
    simp only [pt v e he]
    exact (D.valid e).1
  · intro v
    obtain ⟨e,he⟩ := key v
    simp only [pt v e he]
    refine (D.valid e).2.trans ?_
    have z : (∀ k < r, e k = 0) ↔ v = 0 := by
      constructor
      · intro h
        funext i
        have := h i i.isLt
        rw [he i] at this
        exact neg_eq_zero.mp this
      · rintro rfl k hk
        exact (he ⟨k,hk⟩).trans (by simp)
    by_cases hv : v = 0
    · rw [if_pos hv]
      have a := z.mpr hv
      simp only [Character.delta]
      rw [if_pos (by simpa using a),Int.cast_one]
    · rw [if_neg hv]
      have a := mt z.mp hv
      simp only [Character.delta]
      rw [if_neg (by simpa using a),Int.cast_zero]

theorem softened_eq (x C : ℝ) (b : ℕ) : Contour.softened x C b = lowMajorant x C b := rfl

theorem pow_le_low {x C : ℝ} (hx : 0 ≤ x) {b : ℕ} (h : b ≠ 0 → 0 < C) :
    x^b ≤ lowMajorant x C b := by
  by_cases hb : b = 0
  · subst hb; simp [lowMajorant]
  · have := low_depletion hx (h hb) (Nat.zero_le b)
    simpa using this

theorem lowMajorant_zero (x C : ℝ) : lowMajorant x C 0 = 1 := by simp [lowMajorant]

theorem lowMajorant_nonneg {x C : ℝ} {b : ℕ} (h : b ≠ 0 → 0 ≤ C) : 0 ≤ lowMajorant x C b := by
  by_cases hb : b = 0
  · subst hb; simp [lowMajorant]
  · exact mul_nonneg (pow_nonneg (h hb) _) (Real.exp_pos _).le

/-- The majorant used for the tail comparison lies below the contour majorant. -/
theorem farSharp_core (A : Layout) (L n u K : ℕ) (f g : ℕ → ℕ) (ks : List ℕ)
    (hr : Contour.Runs ks A.H) (sorted : A.H.Pairwise (· ≥ ·))
    (hn : u ≤ n) (hg : ∀ k, u < k → g k = 0) (hK : tailDegree A.first A.second L ≤ K)
    (hd : 1 ≤ tailDegree A.first A.second L)
    (hf : ∀ k, 1 ≤ k → omitOnes f (tailDegree A.first A.second L) k = Contour.reduced g k)
    (C : ℕ → ℝ) (hC : ∀ k, 1 ≤ k → Contour.reduced g k ≠ 0 → 0 < C k)
    (ρ : Radii) (x : T A.H.length) (J : ℂ) :
    (EqualBlock.mass ks:ℝ) * (‖J‖ * farSharp A L n f C (radiusNodes ρ x)) ≤
      Contour.coreMajorant ρ x (A.H ++ [1]) ks J g C K u := by
  let d := tailDegree A.first A.second L
  let W := max n (max K u)
  let tr (k : ℕ) := ‖tracePower (radiusNodes ρ x) k‖
  have t0 (k) : 0 ≤ tr k := norm_nonneg _
  have rg (k : ℕ) (h : u < k) : Contour.reduced g k = 0 := by
    rw [Contour.reduced,hg k h]; split <;> rfl
  -- the two products as single products over a common range
  let a (k : ℕ) : ℝ := if k+1 ≤ d then lowMajorant (tr (k+1)) (C (k+1)) (Contour.reduced g (k+1))
    else tr (k+1) ^ Contour.reduced g (k+1)
  let b (k : ℕ) : ℝ := if k+1 ≤ K then lowMajorant (tr (k+1)) (C (k+1)) (Contour.reduced g (k+1))
    else tr (k+1) ^ Contour.reduced g (k+1)
  have a0 (k) : 0 ≤ a k := by
    unfold a
    split
    · exact lowMajorant_nonneg fun h => (hC _ (by omega) h).le
    · exact pow_nonneg (t0 _) _
  have ab (k) : a k ≤ b k := by
    unfold a b
    by_cases h : k+1 ≤ d
    · rw [if_pos h,if_pos (h.trans hK)]
    · rw [if_neg h]
      split
      · exact pow_le_low (t0 _) (hC _ (by omega))
      · exact le_rfl
  have a1 (k) (h : u ≤ k) : a k = 1 := by
    unfold a
    rw [rg (k+1) (by omega),lowMajorant_zero,pow_zero,ite_self]
  have one (k : ℕ) (h : 1 ≤ k) : f k = Contour.reduced g k ∨ k = 1 := by
    by_cases e : k = 1
    · exact .inr e
    · left; rw [← hf k h,omitOnes,if_neg e]
  have left : farSharp A L n f C (radiusNodes ρ x) =
      ‖coreWeyl A (radiusNodes ρ x)‖ * ∏ k ∈ range n, a k := by
    unfold farSharp farMajor corePowers
    rw [mul_assoc,norm_prod,← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun k _ => ?_
    unfold a
    by_cases h : k+1 ≤ d
    · have e : omitOnes (lowProfile d f) d (k+1) = Contour.reduced g (k+1) := by
        rw [← hf (k+1) (by omega)]
        simp only [omitOnes,lowProfile,if_pos h]
        rfl
      have z : highProfile d f (k+1) = 0 := if_pos h
      rw [if_pos h]
      change lowMajorant _ _ (omitOnes (lowProfile d f) d (k+1)) *
        ‖_ ^ highProfile d f (k+1)‖ = _
      rw [e,z,pow_zero,norm_one,mul_one]
    · have e : omitOnes (lowProfile d f) d (k+1) = 0 := by
        simp only [omitOnes,lowProfile,if_neg h]
        split <;> simp
      have z : highProfile d f (k+1) = Contour.reduced g (k+1) := by
        rw [highProfile,if_neg h]
        exact (one (k+1) (by omega)).resolve_right (by omega)
      rw [if_neg h]
      change lowMajorant _ _ (omitOnes (lowProfile d f) d (k+1)) *
        ‖_ ^ highProfile d f (k+1)‖ = _
      rw [e,z,lowMajorant_zero,one_mul,norm_pow]
  have right : (∏ i ∈ range K, Contour.softened ‖Torus.S ρ (i+1:ℕ) x‖ (C (i+1))
        (Contour.reduced g (i+1))) *
      ∏ i ∈ Ico (K+1) (u+1), ‖Torus.S ρ (i:ℕ) x‖ ^ Contour.reduced g i =
      ∏ k ∈ range W, b k := by
    have p : (∏ i ∈ Ico (K+1) (u+1), ‖Torus.S ρ (i:ℕ) x‖ ^ Contour.reduced g i) =
        ∏ k ∈ Ico K W, b k := by
      have q : (∏ i ∈ Ico (K+1) (W+1), ‖Torus.S ρ (i:ℕ) x‖ ^ Contour.reduced g i) =
          ∏ k ∈ Ico K W, b k := by
        rw [← prod_Ico_add' _ K W 1]
        refine prod_congr rfl fun k hk => ?_
        rw [mem_Ico] at hk
        unfold b
        rw [if_neg (by omega),torus_trace]
      rw [← q]
      refine prod_subset ?_ ?_
      · intro k hk
        simp only [mem_Ico] at *
        omega
      · intro k hk hn
        simp only [mem_Ico] at *
        rw [rg k (by omega),pow_zero]
    have l : (∏ i ∈ range K, Contour.softened ‖Torus.S ρ (i+1:ℕ) x‖ (C (i+1))
        (Contour.reduced g (i+1))) = ∏ k ∈ range K, b k := by
      refine prod_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      unfold b
      rw [if_pos (by omega),torus_trace]
      rfl
    rw [p,l]
    exact prod_range_mul_prod_Ico _ (by omega)
  have ext : ∏ k ∈ range W, a k ≤ ∏ k ∈ range W, b k :=
    prod_le_prod (fun k _ => a0 k) (fun k _ => ab k)
  have same : (∏ k ∈ range n, a k) ≤ ∏ k ∈ range W, b k := by
    refine le_trans (le_of_eq ?_) ext
    refine prod_subset (range_subset.mpr (by omega)) fun k _ hk => ?_
    rw [mem_range] at hk
    exact a1 k (by omega)
  have m : mon ρ (Character.target (A.H ++ [1])) x = mon ρ (Character.target A.H) x := by
    unfold mon
    exact prod_congr rfl fun i _ => by rw [target_append _ _ i.isLt]
  have e := congrArg norm (torus_core A ks hr sorted ρ x)
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_natCast] at e
  unfold Contour.coreMajorant
  rw [mul_assoc _ (∏ i ∈ range K, _),right,m,left]
  have q := mul_le_mul_of_nonneg_left same (mul_nonneg (norm_nonneg J)
    (mul_nonneg (Nat.cast_nonneg (EqualBlock.mass ks)) (norm_nonneg (coreWeyl A (radiusNodes ρ x)))))
  refine le_trans (le_of_eq (by ring)) (q.trans (le_of_eq ?_))
  rw [← e]
  ring

theorem torus_measurable {r : ℕ} (D : OPAC038.Torus.Iterated.Stage.Param (T r) r)
    (w : ∀ (i : ℕ) (k : ℤ), Measurable fun x => wave (D.radius x) i k (D.angle x)) :
    (∀ e : Character.Exp, Measurable fun x => mon (D.radius x) e (D.angle x)) ∧
    (∀ ps : List (ℕ × ℕ), Measurable fun x => discriminant (D.radius x) ps (D.angle x)) ∧
    ∀ k : ℤ, Measurable fun x => Torus.S (D.radius x) k (D.angle x) := by
  refine ⟨fun e => ?_,fun ps => ?_,fun k => ?_⟩
  · unfold mon
    exact Finset.measurable_prod _ fun i _ => w i _
  · induction ps with
    | nil => simp only [discriminant,List.map_nil,List.prod_nil]; exact measurable_const
    | cons p ps ih =>
      simp only [discriminant,List.map_cons,List.prod_cons] at ih ⊢
      exact (measurable_const.sub ((w _ _).mul (w _ _))).mul ih
  · unfold Torus.S
    generalize List.range r = l
    induction l with
    | nil => simp only [engine,List.map_nil,List.sum_nil]; exact measurable_const
    | cons i l ih =>
      simp only [engine,List.map_cons,List.sum_cons] at ih ⊢
      exact (w _ _).add ih

/-- One set of contour data gives the finite pattern test. -/
theorem pattern_of_contour (A : Layout) (L n u : ℕ) (f g : ℕ → ℕ) {N m ε η : ℝ} {K : ℕ}
    (P : Contour.CorePattern u (A.H ++ [1]) A.H.length g N m ε η K)
    (sorted : A.H.Pairwise (· ≥ ·)) (hu : 0 < u) (hn : u ≤ n)
    (hg : ∀ k, u < k → g k = 0) (hN : 8 ≤ N)
    (hd : 1 ≤ tailDegree A.first A.second L)
    (hK : tailDegree A.first A.second L ≤ K)
    (hf : ∀ k, 1 ≤ k → omitOnes f (tailDegree A.first A.second L) k = Contour.reduced g k)
    (h1 : tailDegree A.first A.second L < f 1) :
    PatternTest A L n f N m 2 ε η := by
  let r := A.H.length
  let μ := coreMeasure r
  let d := tailDegree A.first A.second L
  let D := P.D
  let Z := fun x => radiusNodes (D.radius x) (D.angle x)
  have hr : Contour.Runs P.ks A.H := by
    have := P.runs
    rwa [List.dropLast_concat] at this
  let c : ℝ := EqualBlock.mass P.ks
  have cp : 0 < c := by unfold c; exact_mod_cast EqualBlock.positive P.ks
  let U := fun x => D.jac x * symCore A L n f (Z x)
  have hU (x) : Contour.coreDensity (P.D.radius x) (P.D.angle x) u (A.H ++ [1]) P.ks g
      (P.D.jac x) =
      (c:ℂ) * U x := by
    rw [density_core A L n u f g P.ks hr sorted hu hn hg hf]
    push_cast [c]
    rfl
  let E (b : Finset (Fin r)) := {x : T r | P.label x = b}
  have hz : CoreMoments μ Z D.jac := moments_core D
  have iU : Integrable U μ := symCore_integrable A L n (by omega) f hz
  have main := P.main
  have mass := P.mass
  simp only [hU] at main mass
  rw [integral_const_mul] at main
  simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg cp.le] at mass
  rw [integral_const_mul] at mass
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at main
  let M := ∫ x in E ∅, ‖U x‖ ∂μ
  change |c*M - P.X| ≤ P.X/10 at mass
  have xp := P.pos
  have reU : (∫ x in E ∅, (U x).re ∂μ) = (∫ x in E ∅, U x ∂μ).re :=
    integral_re iU.integrableOn
  change |c*(∫ x in E ∅, U x ∂μ).re - P.X| ≤ P.X/10 at main
  rw [← reU] at main
  have m1 := abs_le.mp mass
  have m2 := abs_le.mp main
  have Mp : 0 < M := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos cp.le h
    linarith only [this,m1.1,xp]
  let F := fun x => ‖D.jac x‖ * farSharp A L n f (P.C x) (Z x)
  have rne (k : ℕ) (hk : 1 ≤ k) (h : f k ≠ 0) : Contour.reduced g k ≠ 0 := by
    rw [← hf k hk,omitOnes]
    split
    · rename_i e; subst e; omega
    · exact h
  have hC (x) (k : ℕ) (hk : 1 ≤ k) (h : Contour.reduced g k ≠ 0) : 0 < P.C x k :=
    lt_of_lt_of_le (by linarith only [hN]) (P.size_low x k hk h)
  have F0 (x) : 0 ≤ F x := by
    refine mul_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg (norm_nonneg _)
      (prod_nonneg fun k _ => lowMajorant_nonneg fun h => ?_)) (norm_nonneg _))
    by_cases hkd : k+1 ≤ d
    · have e : omitOnes (lowProfile d f) d (k+1) = Contour.reduced g (k+1) := by
        rw [← hf (k+1) (by omega)]
        simp only [omitOnes,lowProfile,if_pos hkd]
        rfl
      exact (hC x (k+1) (by omega) (by rw [← e]; exact h)).le
    · exact absurd (by simp only [omitOnes,lowProfile,if_neg hkd]; split <;> simp) h
  obtain ⟨wm,wd,ws⟩ := torus_measurable D P.waves
  have trm (k : ℕ) : Measurable fun x => tracePower (Z x) k := by
    have := ws k
    simpa only [torus_trace] using this
  have cw : Measurable fun x => coreWeyl A (Z x) := by
    have e : (fun x => coreWeyl A (Z x)) = fun x => (c:ℂ)⁻¹ *
        (mon (D.radius x) (Character.target A.H) (D.angle x) *
          (discriminant (D.radius x) (reverseAll 0 P.ks) (D.angle x) *
            discriminant (D.radius x) (roots r) (D.angle x))) := by
      funext x
      rw [torus_core A P.ks hr sorted]
      have : (c:ℂ) ≠ 0 := by exact_mod_cast cp.ne'
      rw [show ((EqualBlock.mass P.ks:ℕ):ℂ) = (c:ℂ) by simp [c],inv_mul_cancel_left₀ this]
    rw [e]
    exact measurable_const.mul ((wm _).mul ((wd _).mul (wd _)))
  have mF : Measurable F := by
    refine P.jac.norm.mul ((cw.norm.mul (Finset.measurable_prod _ fun k _ => ?_)).mul
      (Finset.measurable_prod _ fun k _ => (trm _).pow_const _).norm)
    unfold lowMajorant
    have a := P.sizes (k+1)
    have b := (trm (k+1)).norm
    exact (a.pow_const _).mul (Real.measurable_exp.comp ((((b.pow_const 2).sub
      (a.pow_const 2)).const_mul _).div ((a.pow_const 2).const_mul _)))
  have cell := P.cell (fun x => c * F x) (mF.const_mul c) (fun x => mul_nonneg cp.le (F0 x))
    (fun x => farSharp_core A L n u _ f g P.ks hr sorted hn hg hK hd hf (P.C x) (hC x)
      (D.radius x) (D.angle x) (D.jac x))
  have cell' (b : Finset (Fin r)) (hb : b ≠ ∅) : IntegrableOn F (E b) μ ∧
      (∫ x in E b, F x ∂μ) ≤ 2*M*Real.exp (-m*b.card) := by
    obtain ⟨i,le⟩ := cell b hb
    have i' : IntegrableOn F (E b) μ := by
      have := i.const_mul c⁻¹
      refine this.congr (Eventually.of_forall fun x => ?_)
      exact inv_mul_cancel_left₀ cp.ne' _
    refine ⟨i',?_⟩
    rw [integral_const_mul] at le
    apply le_of_mul_le_mul_left _ cp
    refine le.trans ?_
    have q : P.X ≤ 2*(c*M) := by linarith only [m1.1,xp]
    have := mul_le_mul_of_nonneg_left q (Real.exp_pos (-m*b.card)).le
    exact this.trans (le_of_eq (by ring))
  refine ⟨Z,D.jac,P.label,P.C,hz,P.cells,Mp,?_,?_,?_,?_,?_,?_⟩
  · by_contra! h
    have h' := mul_lt_mul_of_pos_left h cp
    have : c*(M/2) = c*M/2 := by ring
    change c*(∫ x in E ∅, (U x).re ∂μ) < c*(M/2) at h'
    rw [this] at h'
    linarith only [h',m1.2,m2.1,xp]
  · intro x i
    exact P.radii x i
  · intro x _
    refine ⟨P.near x,?_⟩
    intro k hk _ h
    have := P.trace x k hk (rne k hk h)
    rwa [torus_trace] at this
  · intro x _ k hk hkd h
    have e : Real.exp (1/2) ≤ 2 :=
      (Real.exp_bound_div_one_sub_of_interval (by norm_num : 0 ≤ (1:ℝ)/2)
        (by norm_num)).trans (by norm_num)
    have := P.size_low x k hk (by rw [← hf k hk]; exact h.ne')
    exact e.trans (by linarith only [this,hN])
  · have cover : (E ∅)ᶜ = ⋃ b ∈ (univ.erase ∅ : Finset (Finset (Fin r))), E b := by
      ext x
      simp only [E,Set.mem_compl_iff,Set.mem_setOf_eq,Set.mem_iUnion,mem_erase,mem_univ,and_true,
        exists_prop,exists_eq_right']
    change IntegrableOn F (E ∅)ᶜ μ
    rw [cover,integrableOn_finset_iUnion]
    exact fun b hb => (cell' b (ne_of_mem_erase hb)).1
  · intro b hb
    exact (cell' b hb.ne_empty).2

/-- The added parts have smaller total degree than the first high power. -/
theorem tail_below_band [Palette] {q L j : ℕ} (hq : 1 ≤ q) (hL : 3 ≤ L) (hj : 2 ≤ j) :
    ∀ᶠ n in atTop, 1 ≤ paperTailDegree q L j n ∧ paperTailDegree q L j n ≤ n ∧
      paperTailDegree q L j n ≤ ⌊(√((pal*patternDegree q L j n:ℕ):ℝ))^((17:ℝ)/20)⌋₊ := by
  let C0 : ℝ := 2 * ((q:ℝ) + 1 / (j:ℝ)) + 6 * q
  let C : ℝ := C0*pal
  have pp := pal_real
  have hC0 : 0 ≤ C0 := by unfold C0; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  have big : Tendsto (fun n : ℕ => (√(n:ℝ)/2)^((1:ℝ)/20)) atTop atTop := by
    refine (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/20)).comp ?_
    exact Limit.grow_sqrt.atTop_div_const (by norm_num)
  filter_upwards [big.eventually (eventually_ge_atTop (2*C+2*L+1)),
    (paper_layout_degree q hq L hL j hj).eventually_const_lt (by norm_num : (1:ℝ)/2 < 1),
    (paper_core j hj).1.eventually (eventually_ge_atTop 0),
    eventually_gt_atTop (3:ℕ)] with n hz half sc hn'
  have hn : 0 < n := by omega
  let d := paperTailDegree q L j n
  let y := √(n:ℝ)
  have np : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have yp : 0 < y := Real.sqrt_pos.mpr np
  have half' := (lt_div_iff₀ np).mp half
  have dn : d ≤ n := by
    by_contra! h
    have e : n - d + 1 = 1 := by omega
    change 1/2*(n:ℝ) < ((n-d+1:ℕ):ℝ) at half'
    rw [e,Nat.cast_one] at half'
    have : (4:ℝ) ≤ n := by exact_mod_cast hn'
    linarith only [half',this]
  have d1 : 1 ≤ d := by
    change 1 ≤ tailDegree _ _ L
    unfold tailDegree
    omega
  refine ⟨d1,dn,Nat.le_floor ?_⟩
  let z := (y/2)^((1:ℝ)/20)
  have z1 : 1 ≤ z := by
    have : (0:ℝ) ≤ L := Nat.cast_nonneg _
    exact le_trans (by linarith only [this,hC]) hz
  have z0 : 0 < z := by linarith only [z1]
  have y2 : 0 ≤ y/2 := by positivity
  have pw (k : ℕ) : z^k = (y/2)^((k:ℝ)/20) := by
    unfold z
    rw [← Real.rpow_natCast,← Real.rpow_mul y2]
    congr 1; ring
  have z20 : z^20 = y/2 := by rw [pw 20]; norm_num
  have root : √y ≤ 2*z^10 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have : (2*z^10)^2 = 4*z^20 := by ring
    rw [this,z20]
    linarith only [yp]
  have scale : paperScale j n ≤ pal*√y := by
    rw [paper_scale_eq]
    have e : pal*√y = √((pal:ℝ)^2*y) := by
      rw [Real.sqrt_mul (by positivity),Real.sqrt_sq pp.le]
    rw [e]
    apply Real.sqrt_le_sqrt
    have rt : √((pal*n:ℕ):ℝ) ≤ (pal:ℝ)^2*y := by
      push_cast
      rw [Real.sqrt_mul pp.le]
      refine mul_le_mul_of_nonneg_right ?_ yp.le
      have := pal_one
      exact (Real.sqrt_le_iff.mpr ⟨pp.le,le_self_pow₀ this (by decide)⟩).trans (le_self_pow₀ this (by decide))
    have a := Limit.alpha_pos
    have a1 : 1 ≤ Limit.alpha := Tilt.Saddle.alpha_bounds.1
    have g : 1 - 1/(j:ℝ) ≤ 1 := by
      have : 0 ≤ 1/(j:ℝ) := by positivity
      linarith only [this]
    have b : √((pal*n:ℕ):ℝ)/Limit.alpha ≤ (pal:ℝ)^2*y :=
      (div_le_self (by positivity) a1).trans rt
    exact (mul_le_mul_of_nonneg_right g (by positivity)).trans (by rw [one_mul]; exact b)
  have dc : (d:ℝ) ≤ C0*paperScale j n + 2*L := by
    let t₁ := ⌊((q : ℝ) + 1 / (j : ℝ)) * paperScale j n⌋₊
    let t₂ := ⌊(q : ℝ) * paperScale j n⌋₊
    have e : d ≤ 2*t₁+6*t₂+2*L := Nat.sub_le _ _
    have e' : (d:ℝ) ≤ 2*t₁+6*t₂+2*L := by exact_mod_cast e
    have a : (t₁:ℝ) ≤ ((q : ℝ) + 1 / (j : ℝ)) * paperScale j n := Nat.floor_le (by positivity)
    have b : (t₂:ℝ) ≤ (q : ℝ) * paperScale j n := Nat.floor_le (by positivity)
    unfold C0
    linarith only [e',a,b]
  have u : y/2 ≤ √(patternDegree q L j n:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    have s : y^2 = n := Real.sq_sqrt np.le
    change 1/2*(n:ℝ) < (patternDegree q L j n:ℝ) at half'
    rw [div_pow,s]
    linarith only [half',np]
  calc
    (d:ℝ) ≤ C*(2*z^10)+2*L := by
      have := mul_le_mul_of_nonneg_left
        (scale.trans (mul_le_mul_of_nonneg_left root pp.le)) hC0
      unfold C
      linarith only [dc,this]
    _ ≤ (2*C+2*L)*z^10 := by
      have : 1 ≤ z^10 := one_le_pow₀ z1
      have l : (0:ℝ) ≤ 2*L := by positivity
      nlinarith only [mul_le_mul_of_nonneg_left this l]
    _ ≤ z*z^10 := mul_le_mul_of_nonneg_right (by
      change 2*C+2*L+1 ≤ z at hz
      linarith only [hz]) (by positivity)
    _ ≤ z^17 := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ z1 (by norm_num)
    _ = (y/2)^((17:ℝ)/20) := by rw [pw 17]; norm_num
    _ ≤ _ := Real.rpow_le_rpow y2 (u.trans (Real.sqrt_le_sqrt (by
      exact_mod_cast Nat.le_mul_of_pos_left _ pal_pos))) (by norm_num)

/-- The core estimate required for the first character limit. -/
theorem pattern_estimate [Palette] : PatternEstimate := by
  intro q hq L hL j hj v hv f hf ht ε hε _ η hη _
  have hj' : (1:ℝ) < j := Nat.one_lt_cast.mpr hj
  have g0 : 0 < 1 - 1/(j:ℝ) := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hj')).mpr hj')
  have g1 : 1 - 1/(j:ℝ) < 1 := sub_lt_self _ (one_div_pos.mpr (zero_lt_one.trans hj'))
  have grow := patternDegree_tendsto hq hL hj
  refine ⟨2,by norm_num,Eventually.frequently ?_⟩
  have low := hv.tendsto_atTop.eventually (tail_below_band hq hL hj)
  have core := (grow.comp hv.tendsto_atTop).eventually
    (Contour.AllRatios.colour_patterns pal_pos Palette.supply _ g0 g1 hε hη)
  have rdy := (grow.comp hv.tendsto_atTop).eventually (prepared_rows hj)
  have wid := hv.tendsto_atTop.eventually (paperPatternWidth_top hq hL hj one_pos)
  filter_upwards [low,core,rdy,wid] with i lo co rd wi
  let n := v i
  let A := atLayout q L j n
  let d := paperTailDegree q L j n
  let u := patternDegree q L j n
  obtain ⟨hd,hdn,hK⟩ := lo
  change 1 ≤ d at hd
  change d ≤ n at hdn
  have ud : u = n - d + 1 := rfl
  have ud' : n - (d-1) = u := by omega
  obtain ⟨typ,ex⟩ := ht i
  change 2*d ≤ f i 1 at typ
  let g := f i - onesProfile (d-1)
  have pg : Profile u g := by
    rw [← ud']
    exact profile_sub_ones ((mem_columns _ _).mp (hf i)) (by omega)
  change Palette.bad (n-(d-1)) g = false at ex
  rw [ud'] at ex
  obtain ⟨con,val⟩ := paper_core_of_ready (k := n-d) rd.2
  have fl : Contour.AllRatios.Floor (1 - 1/(j:ℝ)) (pal*u) (paperPatternWidth q L j n) := by
    intro t hg
    have all := tc_block_floor_all rd.1 hg
    exact ⟨all _ (List.mem_cons_self ..),all _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
      fun b hb => all b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))⟩
  obtain ⟨P⟩ := co (A.H ++ [1]) con g pg ex _ fl
  have len : OPAC038.WindowLaw.rank (A.H ++ [1]) = A.H.length := by
    simp [OPAC038.WindowLaw.rank]
  rw [len] at P
  have so : A.H.Pairwise (· ≥ ·) := (List.pairwise_append.mp val.2.1).1
  have rel : ∀ k, 1 ≤ k → omitOnes (f i) d k = Contour.reduced g k := by
    intro k hk
    by_cases e : k = 1
    · subst e
      simp only [omitOnes,Contour.reduced,if_true,g,Pi.sub_apply,onesProfile]
      omega
    · simp only [omitOnes,Contour.reduced,if_neg e,g,Pi.sub_apply,onesProfile,Nat.sub_zero]
  exact pattern_of_contour A L n u (f i) g P so (by omega) (by omega) (fun k hk => pg.2.1 k hk)
    wi.2.1 hd hK rel (by change d < f i 1; omega)

/-- For every choice of the parameters the sign of the coefficient is the sign of the
product of the two polynomials, for both signs. -/
theorem cluster_sign [Palette] : ClusterSign :=
  sign_of_margin (fixed_margin_of_separate (core_estimate_of_patterns pattern_estimate) tail_estimate)

attribute [local instance] Palette.one in
/-- The normalised trace maximum tends to one. -/
theorem trace_limit : Tendsto traceMaximum atTop (nhds 1) :=
  trace_limit_of_pattern_estimate pattern_estimate

attribute [local instance] Palette.one in
theorem trace_exceeds : ∀ᶠ n in atTop, 1 - 1 / Real.exp 1 < traceMaximum n :=
  exceeds_of_pattern_estimate pattern_estimate

attribute [local instance] Palette.one in
theorem trace_supremum :
    IsLUB degreeMaxima 1 ∧ sSup degreeMaxima = 1 ∧ 1 ∉ degreeMaxima :=
  supremum_of_pattern_estimate pattern_estimate

end Hopkins
