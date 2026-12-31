import SignLaws.Rows

/-!
# The first theorem with even and odd classes

For every `a` with `0 ≤ a ≤ 1` some irreducible representations of the symmetric groups
have a share of negative traces near `a` and almost no vanishing traces, not only among
all classes, but also among the even classes alone and among the odd classes alone.
-/
noncomputable section
open Equiv Equiv.Perm Filter Topology OPAC038 OPAC038.Limit OPAC038.SignCharacter Real
open scoped Classical
namespace SignLaws
attribute [local instance] Hopkins.Palette.one

/-- Among the members of `S`, the share of `neg` differs from `a` by less than `ε` and the
share of `zero` is less than `ε`. -/
def Near {α : Type} (S neg zero : α → Prop) (a ε : ℝ) : Prop :=
  |(Nat.card {x // S x ∧ neg x} : ℝ)/Nat.card {x // S x} - a| < ε ∧
    (Nat.card {x // S x ∧ zero x} : ℝ)/Nat.card {x // S x} < ε

/-- The number of odd classes with a property. -/
def oddShare {n : ℕ} (Q : Classes n → Prop) : ℕ :=
  Nat.card {C : Classes n // Parity.oddClass C ∧ Q C}

theorem share_split {n : ℕ} (Q : Classes n → Prop) :
    oddShare Q + evenShare Q = Nat.card {C : Classes n // Q C} := by
  letI : Finite (Classes n) := Finite.of_surjective _ ConjClasses.mk_surjective
  have c := card_compl (fun C : {C : Classes n // Q C} => Parity.oddClass C.1)
  have e1 : Nat.card {x : {C : Classes n // Q C} // Parity.oddClass x.1} = oddShare Q :=
    Nat.card_congr ⟨fun x => ⟨x.1.1,x.2,x.1.2⟩,fun x => ⟨⟨x.1,x.2.2⟩,x.2.1⟩,
      fun _ => rfl,fun _ => rfl⟩
  have e2 : Nat.card {x : {C : Classes n // Q C} // ¬ Parity.oddClass x.1} = evenShare Q :=
    Nat.card_congr ⟨fun x => ⟨x.1.1,x.2,x.1.2⟩,fun x => ⟨⟨x.1,x.2.2⟩,x.2.1⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [e1,e2] at c
  exact c

theorem share_le {n : ℕ} (Q : Classes n → Prop) :
    evenShare Q ≤ Nat.card {C : Classes n // Q C} ∧
      oddShare Q ≤ Nat.card {C : Classes n // Q C} := by
  have := share_split Q
  constructor <;> omega

theorem even_total : Tendsto (fun n => (evenShare (fun _ : Classes n => True):ℝ)/Singletons.p n)
    atTop (𝓝 (1/2)) := by
  apply evens_all.congr
  intro n
  have := evens_classes (n:=n) (fun f => 0 ≤ f 1)
  rw [← this]
  simp

/-- A row whose shares are right among all classes and among the even classes. -/
def Good (n : ℕ) (r : List ℕ) (a δ : ℝ) : Prop :=
  OPAC038.Reduction.Valid n r ∧
  |(Nat.card {C : Classes n // classValue n r C < 0} : ℝ)/Singletons.p n - a| < δ ∧
  (Nat.card {C : Classes n // classValue n r C = 0} : ℝ)/Singletons.p n < δ ∧
  |(evenShare (fun C : Classes n => classValue n r C < 0) : ℝ)/Singletons.p n - a/2| < δ

theorem good_low {a : ℝ} (h0 : 0 < a) (h1 : a < 1 - exp (-1)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∃ r, Good n r a δ := by
  have e1 := exp_pos (-1)
  have pa : 0 < 1-a := by linarith
  let γ := -log (1-a)
  have g0 : 0 < γ := neg_pos.mpr (log_neg pa (by linarith))
  have g1 : γ < 1 := by
    have : -1 < log (1-a) := (lt_log_iff_exp_lt pa).mpr (by linarith)
    show -log (1-a) < 1
    linarith
  have ga : 1 - exp (-γ) = a := by
    show 1 - exp (- -log (1-a)) = a
    rw [neg_neg,exp_log pa]; ring
  obtain ⟨e,spec,_⟩ := Contour.AllRatios.proposition_two γ g0 g1
  have he : Tendsto (fun n => (evenShare (fun C : Classes n => classValue n (e n) C < 0):ℝ)/
      Singletons.p n) atTop (𝓝 (a/2)) := by
    have := evens_negative g0 g1 spec
    rw [ga] at this
    apply this.congr
    intro n
    rw [← evens_classes (n:=n) (fun f => Character.value n (e n) f < 0)]
    rfl
  have hn := negative_limit g0 g1 spec
  have hz := zero_limit g0 g1 spec
  rw [ga] at hn
  filter_upwards [(Metric.tendsto_nhds.mp he) δ hδ,(Metric.tendsto_nhds.mp hn) δ hδ,
    hz.eventually_lt_const hδ,spec] with n x y z c
  rw [Real.dist_eq] at x y
  change |(negatives n (e n):ℝ)/Nat.card (Classes n) - a| < δ at y
  change (vanishing n (e n):ℝ)/Nat.card (Classes n) < δ at z
  rw [total_eq] at y z
  exact ⟨e n,c.2.1,y,z,x⟩

theorem good_high {a : ℝ} (h0 : 1/2 < a) (h1 : a < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∃ r, Good n r a δ := by
  obtain ⟨q,hq,L,hL,j,hj,l1,l2⟩ := level side_add_le h0 h1 (show 0 < δ/6 by positivity)
  obtain ⟨b1,b2⟩ := abs_lt.mp l1
  have s1 := side_share true hq hL hj (b := a - δ/2) (by linarith)
  have s2 := side_share false hq hL hj (b := 1 - a - δ/2) (by linarith)
  have e1 := side_even true hq hL hj (b := a - δ/2) (by linarith)
  have e2 := side_even false hq hL hj (b := 1 - a - δ/2) (by linarith)
  have size := (Metric.tendsto_nhds.mp even_total) (δ/4) (by positivity)
  filter_upwards [s1,s2,e1,e2,size,Hopkins.paper_layout_fits q hq L hL j hj]
    with n c1 c2 g1 g2 sz fit
  haveI : Nonempty (Classes n) := ⟨ConjClasses.mk 1⟩
  letI : Finite (Classes n) := Finite.of_surjective _ ConjClasses.mk_surjective
  let r := Hopkins.actualRow q L j n
  rw [mass_classes,← total_eq] at c1 c2
  have sh := shares_of_bounds (fun C : Classes n => classValue n r C)
    (a := a) (δ := δ/2) (ε := δ) (by simpa only [Signed,if_true] using c1)
    (by simpa only [Signed,Bool.false_eq_true,if_false] using c2) (by linarith)
  have pp := positive_p n
  rw [total_eq] at sh
  rw [Real.dist_eq] at sz
  have k1 : (a-δ/2)/2 < (evenShare (fun C : Classes n => classValue n r C < 0):ℝ)/
      Singletons.p n := by
    have := evens_classes (n := n) (fun f => Character.value n r f < 0)
    change _ < (evenShare (fun C : Classes n =>
      Character.value n r (profile (representative C)) < 0):ℝ)/_
    rw [this]; simpa only [Signed,if_true] using g1
  have k2 : (1-a-δ/2)/2 < (evenShare (fun C : Classes n => 0 < classValue n r C):ℝ)/
      Singletons.p n := by
    have := evens_classes (n := n) (fun f => 0 < Character.value n r f)
    change _ < (evenShare (fun C : Classes n =>
      0 < Character.value n r (profile (representative C))):ℝ)/_
    rw [this]; simpa only [Signed,Bool.false_eq_true,if_false] using g2
  have add : evenShare (fun C : Classes n => classValue n r C < 0) +
      evenShare (fun C : Classes n => 0 < classValue n r C) ≤
      evenShare (fun _ : Classes n => True) := by
    have s := evens_classes (n := n) (fun f => Character.value n r f < 0)
    have s' := evens_classes (n := n) (fun f => 0 < Character.value n r f)
    have s'' := evens_classes (n := n) (fun _ => True)
    change evenShare (fun C : Classes n => Character.value n r (profile (representative C)) < 0) +
      evenShare (fun C : Classes n => 0 < Character.value n r (profile (representative C))) ≤ _
    rw [s,s',s'']
    unfold evens evenSet
    rw [← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card fun C hC => ?_
      simp only [Finset.mem_union,Finset.mem_filter] at hC ⊢
      tauto
    · refine Finset.disjoint_left.mpr fun C hC hD => ?_
      have x := (mem_evens.mp hC).2.2
      have y := (mem_evens.mp hD).2.2
      omega
  have add' : (evenShare (fun C : Classes n => classValue n r C < 0):ℝ)/Singletons.p n +
      (evenShare (fun C : Classes n => 0 < classValue n r C):ℝ)/Singletons.p n ≤
      (evenShare (fun _ : Classes n => True):ℝ)/Singletons.p n := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast add) pp.le
  have := abs_lt.mp sz
  exact ⟨r,Hopkins.Layout.valid hL fit,sh.1,sh.2,abs_lt.mpr ⟨by linarith,by linarith⟩⟩

theorem good_exists {a : ℝ} (h0 : 0 < a) (h1 : a < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∃ r, Good n r a δ := by
  by_cases ha : a < 1 - exp (-1)
  · exact good_low h0 ha hδ
  · exact good_high (by have := exp_small; linarith [not_lt.mp ha]) h1 hδ

/-- Comparing with half of all classes instead of with the classes of one parity. -/
theorem half_ratio {x y p a δ : ℝ} (hp : 0 < p) (a0 : 0 ≤ a) (a1 : a ≤ 1) (hδ : δ ≤ 1/4)
    (hx : |x/p - a/2| < δ) (hy : |y/p - 1/2| < δ) : 0 < y ∧ |x/y - a| < 8*δ := by
  obtain ⟨x1,x2⟩ := abs_lt.mp hx
  obtain ⟨y1,y2⟩ := abs_lt.mp hy
  have ey : y = y/p*p := by field_simp
  have ex : x = x/p*p := by field_simp
  set u := x/p
  set v := y/p
  have v0 : 1/4 < v := by linarith
  have yp : 0 < y := by rw [ey]; positivity
  have e : x/y = u/v := by rw [ex,ey,mul_div_mul_right _ _ hp.ne']
  refine ⟨yp,?_⟩
  have vp : 0 < v := by linarith
  have d0 : 0 < δ := by linarith
  rw [e,abs_lt]
  constructor
  · have : a - 8*δ < u/v := by
      rw [lt_div_iff₀ vp]
      nlinarith
    linarith
  · have : u/v < a + 8*δ := by
      rw [div_lt_iff₀ vp]
      nlinarith
    linarith

theorem half_small {z y p δ : ℝ} (hp : 0 < p) (hδ : δ ≤ 1/4) (z0 : 0 ≤ z) (hz : z/p < δ)
    (hy : |y/p - 1/2| < δ) : z/y < 8*δ := by
  obtain ⟨y1,_⟩ := abs_lt.mp hy
  have d0 : 0 < δ := lt_of_le_of_lt (by positivity) hz
  have yp : 1/4 * p < y := by rw [← lt_div_iff₀ hp]; linarith
  have y0 : 0 < y := lt_trans (by positivity) yp
  rw [div_lt_iff₀ hp] at hz
  rw [div_lt_iff₀ y0]
  nlinarith

/-- The first theorem of the paper, stated with `Near`. -/
theorem row_near (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
        (_ : Module.Finite ℂ V) (ρ : Representation ℂ (Perm (Fin n)) V),
      IsSimpleModule (MonoidAlgebra ℂ (Perm (Fin n))) ρ.asModule ∧
      (∀ g, (LinearMap.trace ℂ V (ρ g)).im = 0) ∧
      ∀ S : ConjClasses (Perm (Fin n)) → Prop,
        S = (fun _ => True) ∨ S = (fun C => ∀ g, ConjClasses.mk g = C → sign g = 1) ∨
          S = (fun C => ∀ g, ConjClasses.mk g = C → sign g = -1) →
        Near S (fun C => ∀ g, ConjClasses.mk g = C → (LinearMap.trace ℂ V (ρ g)).re < 0)
          (fun C => ∀ g, ConjClasses.mk g = C → LinearMap.trace ℂ V (ρ g) = 0) a ε := by
  let δ := min (ε/32) (1/16)
  have d0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have dε : δ ≤ ε/32 := min_le_left _ _
  have d8 : δ ≤ 1/16 := min_le_right _ _
  let b := (1-2*δ)*a + δ
  have b0 : 0 < b := by
    have : 0 ≤ (1-2*δ)*a := mul_nonneg (by linarith) h0
    show 0 < (1-2*δ)*a + δ; linarith
  have b1 : b < 1 := by
    have : (1-2*δ)*a ≤ (1-2*δ)*1 := mul_le_mul_of_nonneg_left h1 (by linarith)
    show (1-2*δ)*a + δ < 1
    linarith
  have ba : |b-a| ≤ δ := by
    have e : b - a = δ*(1-2*a) := by ring
    rw [e,abs_mul,abs_of_pos d0]
    exact mul_le_of_le_one_right d0.le (abs_le.mpr ⟨by linarith,by linarith⟩)
  have size := (Metric.tendsto_nhds.mp even_total) δ d0
  filter_upwards [good_exists b0 b1 d0,size,eventually_gt_atTop 0] with n hr sz n0
  obtain ⟨r,hv,neg,zero,ev⟩ := hr
  rw [Real.dist_eq] at sz
  have pp := positive_p n
  letI : Finite (Classes n) := Finite.of_surjective _ ConjClasses.mk_surjective
  obtain ⟨V,ad,mo,fd,ρ,si,tr,_⟩ := Hopkins.trace_realisation n0 hv
  have cl : ∀ (C : Classes n) (g : Perm (Fin n)), ConjClasses.mk g = C →
      LinearMap.trace ℂ V (ρ g) = (classValue n r C : ℂ) := by
    intro C g hg
    rw [tr,classValue,← hg,class_profile]
  have eN : (fun C : Classes n => ∀ g, ConjClasses.mk g = C →
      (LinearMap.trace ℂ V (ρ g)).re < 0) = (fun C => classValue n r C < 0) := by
    funext C
    apply propext
    constructor
    · intro h
      have := h _ (mk_repr C)
      rw [cl C _ (mk_repr C),Complex.intCast_re] at this
      exact_mod_cast this
    · intro h g hg
      rw [cl C g hg,Complex.intCast_re]
      exact_mod_cast h
  have eZ : (fun C : Classes n => ∀ g, ConjClasses.mk g = C →
      LinearMap.trace ℂ V (ρ g) = 0) = (fun C => classValue n r C = 0) := by
    funext C
    apply propext
    constructor
    · intro h
      have := h _ (mk_repr C)
      rw [cl C _ (mk_repr C)] at this
      exact_mod_cast this
    · intro h g hg
      rw [cl C g hg]
      exact_mod_cast h
  have sg (C : Classes n) (g : Perm (Fin n)) (hg : ConjClasses.mk g = C) :
      sign g = sign (representative C) := by
    have h : IsConj g (representative C) := by
      rw [← ConjClasses.mk_eq_mk_iff_isConj,hg,mk_repr]
    obtain ⟨c,hc⟩ := (_root_.isConj_iff).mp h
    rw [← hc,Equiv.Perm.sign_mul,Equiv.Perm.sign_mul,Equiv.Perm.sign_inv,mul_right_comm,Int.units_mul_self,one_mul]
  have eE : (fun C : Classes n => ∀ g, ConjClasses.mk g = C → sign g = 1) =
      fun C => ¬ Parity.oddClass C := by
    funext C
    apply propext
    constructor
    · intro h
      unfold Parity.oddClass
      rw [h _ (mk_repr C)]; decide
    · intro h g hg
      rw [sg C g hg,even_sign h]
  have eO : (fun C : Classes n => ∀ g, ConjClasses.mk g = C → sign g = -1) =
      fun C => Parity.oddClass C := by
    funext C
    apply propext
    constructor
    · intro h
      unfold Parity.oddClass
      rw [h _ (mk_repr C)]; decide
    · intro h g hg
      rw [sg C g hg]
      rcases Int.units_eq_one_or (sign (representative C)) with s|s
      · unfold Parity.oddClass at h; rw [s] at h; exact absurd h (by decide)
      · exact s
  refine ⟨V,ad,mo,fd,ρ,si,fun g => by rw [tr,Complex.intCast_im],?_⟩
  rw [eN,eZ,eE,eO]
  let N : Classes n → Prop := fun C => classValue n r C < 0
  let Z : Classes n → Prop := fun C => classValue n r C = 0
  let T : Classes n → Prop := fun _ => True
  have tT : Nat.card {C : Classes n // T C} = Singletons.p n := by
    rw [← total_eq]
    exact Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial)
  have move {x : ℝ} {η : ℝ} (h : |x-b| < 8*(2*δ)) (hη : 17*δ ≤ η) : |x-a| < η := by
    have : |x-a| ≤ |x-b|+|b-a| := abs_sub_le x b a
    linarith
  have wide : 17*δ ≤ ε := by linarith
  -- the odd classes are what remains
  have oN : |(oddShare N : ℝ)/Singletons.p n - b/2| < 2*δ := by
    have s := share_split N
    have : (oddShare N:ℝ) = Nat.card {C : Classes n // N C} - evenShare N := by
      rw [← s]; push_cast; ring
    rw [this,sub_div]
    obtain ⟨u1,u2⟩ := abs_lt.mp neg
    obtain ⟨v1,v2⟩ := abs_lt.mp ev
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  have oT : |(oddShare T : ℝ)/Singletons.p n - 1/2| < 2*δ := by
    have s := share_split T
    have : (oddShare T:ℝ) = Singletons.p n - evenShare T := by
      rw [← tT,← s]; push_cast; ring
    rw [this,sub_div,div_self pp.ne']
    obtain ⟨v1,v2⟩ := abs_lt.mp sz
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  have zE : (evenShare Z:ℝ)/Singletons.p n < 2*δ :=
    (div_le_div_of_nonneg_right (by exact_mod_cast (share_le Z).1) pp.le).trans_lt
      (zero.trans (by linarith))
  have zO : (oddShare Z:ℝ)/Singletons.p n < 2*δ :=
    (div_le_div_of_nonneg_right (by exact_mod_cast (share_le Z).2) pp.le).trans_lt
      (zero.trans (by linarith))
  have allE : Nat.card {C : Classes n // ¬ Parity.oddClass C} = evenShare T :=
    Nat.card_congr (Equiv.subtypeEquivRight fun C => by simp [T])
  have allO : Nat.card {C : Classes n // Parity.oddClass C} = oddShare T :=
    Nat.card_congr (Equiv.subtypeEquivRight fun C => by simp [T])
  rintro S (rfl | rfl | rfl)
  · constructor
    · have e : Nat.card {C : Classes n // True ∧ classValue n r C < 0} =
          Nat.card {C : Classes n // N C} :=
        Nat.card_congr (Equiv.subtypeEquivRight fun C => by simp [N])
      rw [e,tT]
      exact move (neg.trans (by linarith)) wide
    · have e : Nat.card {C : Classes n // True ∧ classValue n r C = 0} =
          Nat.card {C : Classes n // Z C} :=
        Nat.card_congr (Equiv.subtypeEquivRight fun C => by simp [Z])
      rw [e,tT]
      exact zero.trans (by linarith)
  · constructor
    · rw [allE]
      exact move (half_ratio pp b0.le b1.le (by linarith) (ev.trans (by linarith))
        (sz.trans (by linarith))).2 wide
    · rw [allE]
      exact (half_small pp (by linarith) (Nat.cast_nonneg _) zE
        (sz.trans (by linarith))).trans_le (by linarith)
  · constructor
    · rw [allO]
      exact move (half_ratio pp b0.le b1.le (by linarith) oN oT).2 wide
    · rw [allO]
      exact (half_small pp (by linarith) (Nat.cast_nonneg _) zO oT).trans_le (by linarith)

/-- The first theorem of the paper. For every `a` between `0` and `1`, every `ε > 0` and
every large `n` there is an irreducible complex representation of the symmetric group with
real traces such that among all classes, among the even classes and among the odd classes
the share of negative traces differs from `a` by less than `ε` and the share of vanishing
traces is less than `ε`. -/
theorem every_row_share (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
        (_ : Module.Finite ℂ V) (ρ : Representation ℂ (Perm (Fin n)) V),
      IsSimpleModule (MonoidAlgebra ℂ (Perm (Fin n))) ρ.asModule ∧
      (∀ g, (LinearMap.trace ℂ V (ρ g)).im = 0) ∧
      ∀ S : ConjClasses (Perm (Fin n)) → Prop,
        S = (fun _ => True) ∨ S = (fun C => ∀ g, ConjClasses.mk g = C → sign g = 1) ∨
          S = (fun C => ∀ g, ConjClasses.mk g = C → sign g = -1) →
        |(Nat.card {C // S C ∧ ∀ g, ConjClasses.mk g = C →
            (LinearMap.trace ℂ V (ρ g)).re < 0} : ℝ)/Nat.card {C // S C} - a| < ε ∧
        (Nat.card {C // S C ∧ ∀ g, ConjClasses.mk g = C →
            LinearMap.trace ℂ V (ρ g) = 0} : ℝ)/Nat.card {C // S C} < ε :=
  row_near a h0 h1 ε hε

/-- The theorem on the alternating groups, for every `a` between `0` and `1`. -/
theorem every_alternating_share (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
        (_ : Module.Finite ℂ V) (ρ : Representation ℂ (alternatingGroup (Fin n)) V),
      IsSimpleModule (MonoidAlgebra ℂ (alternatingGroup (Fin n))) ρ.asModule ∧
      (∀ g, (LinearMap.trace ℂ V (ρ g)).im = 0) ∧
      |(Nat.card {C : ConjClasses (alternatingGroup (Fin n)) // ∀ g, ConjClasses.mk g = C →
          (LinearMap.trace ℂ V (ρ g)).re < 0} : ℝ) /
        Nat.card (ConjClasses (alternatingGroup (Fin n))) - a| < ε ∧
      (Nat.card {C : ConjClasses (alternatingGroup (Fin n)) // ∀ g, ConjClasses.mk g = C →
          LinearMap.trace ℂ V (ρ g) = 0} : ℝ) /
        Nat.card (ConjClasses (alternatingGroup (Fin n))) < ε := by
  let δ := min (ε/2) (1/4)
  have d0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have dε : δ ≤ ε/2 := min_le_left _ _
  have d8 : δ ≤ 1/4 := min_le_right _ _
  let b := (1-2*δ)*a + δ
  have b0 : 0 < b := by
    have : 0 ≤ (1-2*δ)*a := mul_nonneg (by linarith) h0
    show 0 < (1-2*δ)*a + δ; linarith
  have b1 : b < 1 := by
    have : (1-2*δ)*a ≤ (1-2*δ)*1 := mul_le_mul_of_nonneg_left h1 (by linarith)
    show (1-2*δ)*a + δ < 1
    linarith
  have ba : |b-a| ≤ δ := by
    have e : b - a = δ*(1-2*a) := by ring
    rw [e,abs_mul,abs_of_pos d0]
    exact mul_le_of_le_one_right d0.le (abs_le.mpr ⟨by linarith,by linarith⟩)
  filter_upwards [alternating_rows b b0 b1 (ε/2) (by positivity)] with n h
  obtain ⟨V,ad,mo,fd,ρ,si,re,x,z⟩ := h
  refine ⟨V,ad,mo,fd,ρ,si,re,?_,z.trans (by linarith)⟩
  exact (abs_sub_le _ b a).trans_lt (by linarith)

end SignLaws
