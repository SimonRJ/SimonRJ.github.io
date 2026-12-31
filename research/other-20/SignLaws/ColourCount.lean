import SignLaws.ColourLaw
import SignLaws.ColourSupply
import SignLaws.Levels

/-!
# Counting tuples of partitions with any property of the total multiplicities

This is the transfer of `SignLaws.SignCount` for several colours. If a property holds for all
late columns along every convergent typical sequence, then its share among the tuples is
asymptotically at least the probability of the corresponding event for the random series.
-/
noncomputable section
open Real Finset Filter Topology MeasureTheory
namespace SignLaws.Colours
open OPAC038 OPAC038.Tilt OPAC038.Tilt.ExactDegree OPAC038.Singletons SignLaws.Growth Hopkins

/-- The multiplicities of all colours together. -/
def tot {c : ℕ} (F : Fin c → (ℕ → ℕ)) (k : ℕ) : ℕ := ∑ i, F i k

theorem tot_columns {c n : ℕ} {F : Fin c → (ℕ → ℕ)} (h : F ∈ tuples c n) : tot F ∈ columns n :=
  (mem_columns _ _).mpr (mem_tuples.mp h)

/-! ## Deleting parts of size one -/

variable {c n : ℕ}

theorem less_ones (i : Fin c) (r : ℕ) (hr : r ≤ n) (B : (ℕ → ℕ) → Prop) :
    num c n (fun F => r ≤ F i 1 ∧ B (tot F - onesProfile r)) ≤
      num c (n-r) (fun G => B (tot G)) := by
  classical
  rw [num_eq (fun G => B (tot G))]
  refine (num_le (((tuples c (n-r)).filter fun G => B (tot G)).image (up i 1 r)) ?_).trans
    card_image_le
  rintro F hF ⟨l,b⟩
  let G := Function.update F i (fun j => F i j - if j = 1 then r else 0)
  have g : up i 1 r G = F := by
    unfold up G
    rw [Function.update_self,Function.update_idem]
    refine Function.update_eq_iff.mpr ⟨?_,fun _ _ => rfl⟩
    funext j
    unfold bump
    by_cases q : j = 1
    · subst q; simp only [if_true]; omega
    · simp [q]
  have t : tot F - onesProfile r = tot G := by
    funext j
    have e (x : Fin c) : F x j = G x j + if x = i then (if j = 1 then r else 0) else 0 := by
      rw [← congrFun (congrFun g x) j]
      unfold up bump
      by_cases q : x = i
      · subst q; simp
      · rw [Function.update_of_ne q,if_neg q,add_zero]
    show tot F j - onesProfile r j = tot G j
    unfold tot
    simp_rw [e]
    rw [sum_add_distrib,sum_ite_eq' univ i,if_pos (mem_univ i)]
    unfold onesProfile
    omega
  refine mem_image.mpr ⟨G,mem_filter.mpr ⟨?_,t ▸ b⟩,g⟩
  apply (up_mem (m:=n-r) i one_pos r G).mp
  rw [g,one_mul,Nat.sub_add_cancel hr]
  exact hF

theorem many_ones (hc : 0 < c) (i : Fin c) (r : ℕ → ℕ)
    (hr : Tendsto (fun n => (r n:ℝ)/√n) atTop (𝓝 0)) :
    Few c (fun n F => ¬ r n ≤ F i 1) := by
  classical
  have lw := coloured_law hc
  have e : Tendsto (fun n => 1-(coloured c (n-r n):ℝ)/coloured c n) atTop (𝓝 0) := by
    simpa using (lw.ratio hr).const_sub 1
  refine few_of e ?_
  filter_upwards [(Limit.shift_growth hr).2.1] with n hn
  have p := lw.pp n
  rw [mul_sub,mul_one,mul_div_cancel₀ _ p.ne']
  have a := large_card (m:=n-r n) i one_pos (r n)
  rw [one_mul,Nat.sub_add_cancel hn.le,num_eq] at a
  have b := filter_card_add_filter_neg_card_eq_card (s:=tuples c n) (fun F => r n ≤ F i 1)
  rw [a,tuples_card] at b
  rw [num_eq]
  have b' : (coloured c (n-r n):ℝ)+((tuples c n).filter (fun F => ¬ r n ≤ F i 1)).card =
      coloured c n := by exact_mod_cast b
  linarith only [b']

section Palette
variable [Palette]

/-- The property that the exceptional columns of the palette are rare. -/
def Rare : Prop := Few pal (fun n F => ¬ Palette.bad n (tot F) = false)

theorem prepared_few (rare : Rare) (q L j : ℕ) (hj : 2 ≤ j) :
    Few pal (fun n F => ¬ prepared Palette.bad q L j n (tot F)) := by
  let i : Fin pal := ⟨0,pal_pos⟩
  let d := paperTailDegree q L j
  have small := tail_sqrt_small q L j hj
  have grow := tail_reduced_grows q L j hj
  have first := many_ones pal_pos i (fun n => 2*d n) small
  have second : Few pal (fun n F => d n - 1 ≤ F i 1 ∧
      ¬ Palette.bad (n-(d n-1)) (tot F - onesProfile (d n-1)) = false) := by
    refine few_of (rare.comp grow) ?_
    filter_upwards [(Limit.shift_growth small).2.1] with n hn
    have hn' : d n - 1 ≤ n := by have : 2*d n < n := hn; omega
    have a := less_ones (c:=pal) (n:=n) i (d n-1) hn'
      (fun f => ¬ Palette.bad (n-(d n-1)) f = false)
    have p := (coloured_law pal_pos).pp (n-(d n-1))
    have m : (coloured pal (n-(d n-1)):ℝ) ≤ coloured pal n := by
      exact_mod_cast (coloured_law pal_pos).mono (Nat.sub_le _ _)
    refine (Nat.cast_le.mpr a).trans ?_
    show _ ≤ (coloured pal n:ℝ)*((num pal (n-(d n-1)) _:ℝ)/coloured pal (n-(d n-1)))
    rw [mul_div_assoc',le_div_iff₀ p,mul_comm]
    exact mul_le_mul_of_nonneg_right m (Nat.cast_nonneg _)
  refine (first.or second).mono (Eventually.of_forall fun n F _ h => ?_)
  by_contra w
  push_neg at w
  obtain ⟨w1,w2⟩ := w
  have t : F i 1 ≤ tot F 1 := single_le_sum (f:=fun x => F x 1) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have w1' : 2*d n ≤ F i 1 := w1
  apply h
  refine ⟨w1'.trans t,?_⟩
  by_contra b
  exact b (w2 (by omega))

/-! ## Tightness -/

theorem stretch_pos {n : ℕ} (hn : 0 < n) : 0 < stretch Limit.alpha n := by
  have := pal_pos
  have : 0 < pal*n := Nat.mul_pos this hn
  exact div_pos (Real.sqrt_pos.mpr (by exact_mod_cast this)) Limit.alpha_pos

/-- The size of one colour is at least comparable to its share of the total size. -/
theorem stretch_scale : ∀ᶠ n : ℕ in atTop,
    (lengthScale (n/pal):ℝ) ≤ 2*(stretch Limit.alpha n/pal) := by
  filter_upwards [(mean_top pal_pos).eventually (eventually_ge_atTop 4)] with n hn
  have pr := pal_real
  have ap := Limit.alpha_pos
  have a2 := Saddle.alpha_bounds.2
  change Limit.alpha ≤ 36/25 at a2
  have hi := (length_bounds (n/pal)).2
  have m4 : (4:ℝ) ≤ ((n/pal:ℕ):ℝ) := by exact_mod_cast hn
  have w : 2 ≤ √((n/pal:ℕ):ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have n1 : (pal:ℝ)*((n/pal:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n pal
  have key : (pal:ℝ)*√((n/pal:ℕ):ℝ) ≤ √((pal*n:ℕ):ℝ) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left n1 pr.le]
  have one : 1 ≤ √((n/pal:ℕ):ℝ)/Limit.alpha := by
    rw [le_div_iff₀ ap]; linarith
  have : √((n/pal:ℕ):ℝ)/Limit.alpha ≤ stretch Limit.alpha n/pal := by
    unfold stretch
    rw [div_div,div_le_div_iff₀ ap (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right key ap.le]
  linarith only [hi,one,this]

theorem tot_tight {ε : ℝ} (hε : 0 < ε) : ∃ B : ℝ, ∀ᶠ n in atTop,
    (num pal n (fun F => ∃ k, B < (tot F k:ℝ)/stretch Limit.alpha n):ℝ)/coloured pal n ≤ ε := by
  have pr := pal_real
  have lim2 : Tendsto (fun B : ℝ => exp (-(1/3*B))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 1/3))
  have lim : Tendsto (fun B : ℝ => 4*pal*exp (-(1/3*B))) atTop (𝓝 0) := by
    simpa only [mul_zero] using lim2.const_mul (4*(pal:ℝ))
  obtain ⟨B,b1,b2,b3⟩ := ((lim.eventually (gt_mem_nhds hε)).and
    ((lim2.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).and
      (eventually_gt_atTop 0))).exists
  refine ⟨B,?_⟩
  filter_upwards [stretch_scale,(coloured_law pal_pos).upper_scale,
    (mean_top pal_pos).eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with n sc rat mp np
  have s0 := stretch_pos np
  set s := stretch Limit.alpha n
  have L0 : (0:ℝ) < lengthScale (n/pal) := by exact_mod_cast length_positive mp
  set x := exp (-(1/3*B))
  have x0 : 0 < x := exp_pos _
  let r := ⌈B*(s/pal)⌉₊
  have rl : B*(s/pal) ≤ r := Nat.le_ceil _
  have step (i : Fin pal) (k : ℕ) (hk : 0 < k) :
      (num pal n (fun F => r ≤ F i k):ℝ) ≤ coloured pal n*(2*x^k) := by
    by_cases q : k*r ≤ n
    · have a := large_card (m:=n-k*r) i hk r
      rw [Nat.sub_add_cancel q] at a
      rw [a]
      refine (rat _ q).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
        (by norm_num)) (Nat.cast_nonneg _))
      rw [← Real.exp_nat_mul]
      apply exp_le_exp.mpr
      rw [mul_neg]
      apply neg_le_neg
      rw [le_div_iff₀ L0]
      push_cast
      have kr : (0:ℝ) ≤ k := Nat.cast_nonneg _
      have h1 := mul_le_mul_of_nonneg_left sc (by positivity : 0 ≤ (k:ℝ)*(1/3*B))
      have h2 := mul_le_mul_of_nonneg_left rl (by positivity : 0 ≤ 2/3*(k:ℝ))
      linarith only [h1,h2]
    · rw [num_none fun F h t => q ((Nat.mul_le_mul_left k t).trans (size_le h i k))]
      simp; positivity
  have sub : num pal n (fun F => ∃ k, B < (tot F k:ℝ)/s) ≤
      num pal n (fun F => ∃ p ∈ (univ : Finset (Fin pal)) ×ˢ range n, r ≤ F p.1 (p.2+1)) := by
    refine num_mono fun F hF h => ?_
    obtain ⟨k,hk⟩ := h
    rw [lt_div_iff₀ s0] at hk
    have ex : ∃ i : Fin pal, B*(s/pal) < F i k := by
      by_contra w
      push_neg at w
      have : (tot F k:ℝ) ≤ ∑ _i : Fin pal, B*(s/pal) := by
        unfold tot; push_cast; exact sum_le_sum fun i _ => w i
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_left_comm,
        mul_div_cancel₀ _ pr.ne'] at this
      linarith
    obtain ⟨i,hi⟩ := ex
    have t : r ≤ F i k := Nat.ceil_le.mpr hi.le
    have p := mem_tuples.mp hF
    have f0 : F i k ≠ 0 := by
      intro z
      rw [z] at hi
      have : 0 < B*(s/pal) := by positivity
      simp at hi; linarith
    have k0 : k ≠ 0 := by
      rintro rfl; exact f0 (sum_eq_zero_iff.mp p.1 i (mem_univ i))
    have kn : k ≤ n := by
      by_contra w
      exact f0 (sum_eq_zero_iff.mp (p.2.1 k (by omega)) i (mem_univ i))
    exact ⟨(i,k-1),mem_product.mpr ⟨mem_univ _,mem_range.mpr (by omega)⟩,by
      rwa [show k-1+1 = k by omega]⟩
  have cp := (coloured_law pal_pos).pp n
  rw [div_le_iff₀ cp]
  refine (Nat.cast_le.mpr (sub.trans (num_exists _ _))).trans ?_
  push_cast
  rw [sum_product]
  have geo : ∑ k ∈ range n, x^(k+1) ≤ 2*x := by
    have g := geom_sum_mul_neg x n
    have e : ∑ k ∈ range n, x^(k+1) = x*∑ k ∈ range n, x^k := by
      rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    rw [e]
    have G0 : 0 ≤ ∑ k ∈ range n, x^k := sum_nonneg fun k _ => by positivity
    have : ∑ k ∈ range n, x^k ≤ 2 := by nlinarith [pow_pos x0 n]
    nlinarith only [mul_le_mul_of_nonneg_left this x0.le]
  refine (sum_le_sum fun i _ => (sum_le_sum fun k _ => step i (k+1) k.succ_pos)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,← mul_sum]
  have h1 := mul_le_mul_of_nonneg_left geo (by positivity : 0 ≤ (pal:ℝ)*(coloured pal n*2))
  have h2 := mul_le_mul_of_nonneg_right b1.le cp.le
  linarith only [h1,h2]

/-! ## The transfer -/

/-- A test compares one coordinate with a rational threshold. -/
abbrev Quiz := Pos pal × ℚ

def Meets (x : Pos pal → ℝ) (t : Quiz) : Prop := (t.2:ℝ) ≤ x t.1

instance : Encodable (Pos pal) := inferInstance
instance : Nonempty Quiz := ⟨((⟨0,pal_pos⟩,0),0)⟩

def quizzes (l : ℕ) : Finset Quiz :=
  (range l).image (Classical.choose (exists_surjective_nat Quiz))

theorem quizzes_exhaust (t : Quiz) : ∀ᶠ l in atTop, t ∈ quizzes l := by
  obtain ⟨i,hi⟩ := (Classical.choose_spec (exists_surjective_nat Quiz)) t
  exact (eventually_gt_atTop i).mono fun _ h =>
    mem_image.mpr ⟨i,mem_range.mpr h,hi⟩

theorem coordinate_of_quizzes {g : ℕ → Pos pal → ℝ} {y : Pos pal → ℝ}
    (h : ∀ t : Quiz, ∀ᶠ i in atTop, Meets (g i) t ↔ Meets y t)
    (d : Pos pal) : Tendsto (fun i => g i d) atTop (𝓝 (y d)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn ha
    filter_upwards [h (d,q)] with i hi
    exact hq.trans_le (hi.mpr hq'.le)
  · intro a ha
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn ha
    filter_upwards [h (d,q)] with i hi
    exact (lt_of_not_ge (fun he => not_le.mpr hq (hi.mp he))).trans hq'

theorem quizzes_rectangle (s : Finset Quiz) :
    ∃ (S : Finset (Pos pal)) (a : Pos pal → ℝ), (∀ k ∈ S, 0 ≤ a k) ∧
      ∀ (x : Pos pal → ℝ), (∀ k, 0 ≤ x k) →
        ((∀ t ∈ s, Meets x t) ↔ ∀ k ∈ S, a k ≤ x k) := by
  classical
  let S := s.image Prod.fst
  let B (k : Pos pal) := insert (0 : ℝ)
    ((s.filter (fun t => t.1 = k)).image (fun t => (t.2 : ℝ)))
  have hzero (k : Pos pal) : 0 ∈ B k := mem_insert_self _ _
  let a (k : Pos pal) := (B k).max' ⟨0, hzero k⟩
  refine ⟨S, a, fun k _ => le_max' (B k) _ (hzero k), ?_⟩
  intro x hx
  constructor
  · intro ht k _
    apply max'_le
    intro c hc
    rcases mem_insert.mp hc with rfl | hc
    · exact hx k
    obtain ⟨t, htk, rfl⟩ := mem_image.mp hc
    obtain ⟨hts, rfl⟩ := mem_filter.mp htk
    exact ht t hts
  · intro ha t ht
    have hk : t.1 ∈ S := mem_image.mpr ⟨t, ht, rfl⟩
    have hc : (t.2 : ℝ) ∈ B t.1 :=
      mem_insert.mpr (Or.inr (mem_image.mpr ⟨t, mem_filter.mpr ⟨ht, rfl⟩, rfl⟩))
    exact (le_max' _ _ hc).trans (ha _ hk)

theorem meets_measurable (t : Quiz) : MeasurableSet {ω | Meets (limitAt ω) t} :=
  measurableSet_le measurable_const (limitAt_measurable t.1)

/-- The law of every property that depends on finitely many tests. -/
theorem quiz_limit (s : Finset Quiz) (P : (Pos pal → ℝ) → Prop)
    (hP : ∀ x y, (∀ t ∈ s, Meets x t ↔ Meets y t) → P x → P y) :
    Tendsto (fun n => (num pal n (fun F => P (scaled n F)):ℝ)/coloured pal n) atTop
      (𝓝 (model.real {ω | P (limitAt ω)})) := by
  classical
  let Q (o : Quiz → Prop) : Prop := ∃ x, (∀ t ∈ s, Meets x t ↔ o t) ∧ P x
  have hQ (x : Pos pal → ℝ) : Q (Meets x) ↔ P x :=
    ⟨fun ⟨y,h,p⟩ => hP y x h p,fun p => ⟨x,fun _ _ => Iff.rfl,p⟩⟩
  have main := bool_limit (T:=Quiz)
    (fun n R => (num pal n (fun F => R (Meets (scaled n F))):ℝ)/coloured pal n)
    (fun R => model.real {ω | R (Meets (limitAt ω))})
    (fun n R t => by
      beta_reduce
      rw [← add_div]
      congr 1
      rw [num_eq,num_eq,num_eq]
      have := filter_card_add_filter_neg_card_eq_card
        (s:=(tuples pal n).filter (fun F => R (Meets (scaled n F))))
        (fun F => Meets (scaled n F) t)
      rw [filter_filter,filter_filter] at this
      rw [add_comm]
      exact_mod_cast this)
    (fun R t => by
      have := measureReal_diff_add_inter (μ:=model)
        (s:={ω | R (Meets (limitAt ω))}) (meets_measurable t)
      exact this)
    (fun n => by beta_reduce; rw [num_none fun _ _ => id]; simp)
    (by simp)
    (fun r => by
      obtain ⟨S,a,ha,he⟩ := quizzes_rectangle r
      have := count_limit S a ha
      simp_rw [he _ (scaled_nonneg _ _),he _ (limitAt_nonneg _)]
      exact this)
    s Q (fun x y h ⟨z,hz,p⟩ => ⟨z,fun t ht => (hz t ht).trans (h t ht),p⟩)
  simp_rw [hQ] at main
  exact main

private def Cert (B : ℝ) (V typ : ℕ → (ℕ → ℕ) → Prop) (l : ℕ) (y : Pos pal → ℝ) : Prop :=
  ∀ n ≥ l, ∀ F ∈ tuples pal n, typ n (tot F) → (∀ k, (tot F k:ℝ)/stretch Limit.alpha n ≤ B) →
    (∀ t ∈ quizzes l, Meets (scaled n F) t ↔ Meets y t) → V n (tot F)

private theorem cert_tests (B : ℝ) (V typ : ℕ → (ℕ → ℕ) → Prop)
    (l : ℕ) (x y : Pos pal → ℝ) (h : ∀ t ∈ quizzes l, Meets x t ↔ Meets y t)
    (hx : Cert B V typ l x) : Cert B V typ l y := by
  intro n hn f hf ht hb he
  exact hx n hn f hf ht hb (fun t ht => (he t ht).trans (h t ht).symm)

theorem limit_sum (ω : ℕ → ℝ) (k : ℕ) :
    ∑ i : Fin pal, limitAt ω (i,k) = exponentialX ω (k+1)/((k+1:ℕ):ℝ) := by
  have pr := pal_real
  unfold limitAt exponentialX
  dsimp only
  rw [← sum_div,← Fin.sum_univ_eq_sum_range (fun i => baseX ω (pal*(k+1)+i)) pal,div_div]
  push_cast; rfl

private theorem eventually_cert (B : ℝ) {ω : ℕ → ℝ} {V typ : ℕ → (ℕ → ℕ) → Prop}
    (h : Input (stretch Limit.alpha) (exponentialX ω) V typ) :
    ∀ᶠ l in atTop, Cert B V typ l (limitAt ω) := by
  by_contra hn
  have fail := frequently_atTop.mp (not_eventually.mp hn)
  have bad (i : ℕ) : ∃ l ≥ i, ∃ n ≥ l, ∃ F ∈ tuples pal n, typ n (tot F) ∧
      (∀ k, (tot F k:ℝ)/stretch Limit.alpha n ≤ B) ∧
      (∀ t ∈ quizzes l, Meets (scaled n F) t ↔ Meets (limitAt ω) t) ∧
      ¬ V n (tot F) := by
    obtain ⟨l,hl,hl'⟩ := fail i
    unfold Cert at hl'
    push_neg at hl'
    obtain ⟨n,hn,f,hf,ht,hb,he,hv⟩ := hl'
    exact ⟨l,hl,n,hn,f,hf,ht,hb,he,hv⟩
  choose l hl n hn' F hf ht hb he hv using bad
  have ltend : Tendsto l atTop atTop := tendsto_atTop_mono hl tendsto_id
  have ntend : Tendsto n atTop atTop := tendsto_atTop_mono hn' ltend
  obtain ⟨φ,hφ,hmono⟩ := strictMono_subseq_of_tendsto_atTop ntend
  have hlim : ProfileLimit (stretch Limit.alpha) (exponentialX ω) (n ∘ φ) (fun i => tot (F (φ i))) := by
    refine ⟨?_,B,fun i k => hb (φ i) k⟩
    intro k hk
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have co (d : Pos pal) := coordinate_of_quizzes
      (g := fun i => scaled (n (φ i)) (F (φ i))) (y := limitAt ω) (fun t => by
        filter_upwards [(ltend.comp hφ.tendsto_atTop).eventually (quizzes_exhaust t)] with i hi
        exact he (φ i) t hi) d
    have s := tendsto_finset_sum univ fun i (_ : i ∈ univ) => co (i,k)
    rw [limit_sum] at s
    refine s.congr fun i => ?_
    unfold scaled tot
    push_cast
    rw [← sum_div]; rfl
  obtain ⟨i, hi⟩ := (h _ hmono _ (fun i => tot_columns (hf (φ i))) (fun i => ht (φ i)) hlim).exists
  exact hv (φ i) hi

private theorem cert_count (B : ℝ) (V typ : ℕ → (ℕ → ℕ) → Prop) {l n : ℕ} (hn : l ≤ n) :
    num pal n (fun F => Cert B V typ l (scaled n F)) ≤
    num pal n (fun F => V n (tot F)) + (num pal n (fun F => ¬ typ n (tot F)) +
      num pal n (fun F => ∃ k, B < (tot F k:ℝ)/stretch Limit.alpha n)) := by
  refine (num_mono (fun F hF he => ?_)).trans ((num_or _ _).trans
    (Nat.add_le_add_left (num_or _ _) _))
  by_cases ht : typ n (tot F)
  · by_cases hb : ∃ k, B < (tot F k:ℝ)/stretch Limit.alpha n
    · exact Or.inr (Or.inr hb)
    · exact Or.inl (he n hn F hF ht (fun k => le_of_not_gt (fun h => hb ⟨k,h⟩))
        (fun _ _ => Iff.rfl))
  · exact Or.inr (Or.inl ht)

theorem count_transfer {S : Set (ℕ → ℝ)} {V typ : ℕ → (ℕ → ℕ) → Prop} {b : ℝ}
    (ht : Few pal (fun n F => ¬ typ n (tot F)))
    (hd : ∀ᵐ ω ∂model, ω ∈ S → Input (stretch Limit.alpha) (exponentialX ω) V typ)
    (hb : b < model.real S) :
    ∀ᶠ n in atTop, b < (num pal n (fun F => V n (tot F)):ℝ)/coloured pal n := by
  obtain ⟨d,hbd,hds⟩ := exists_between hb
  obtain ⟨e,hde,hes⟩ := exists_between hds
  obtain ⟨B,hB⟩ := tot_tight (sub_pos.mpr hbd)
  let E := fun l => {ω | Cert B V typ l (limitAt ω)}
  have he : ∀ᶠ l in atTop, e < model.real (E l) := by
    apply eventual_lower hes
    filter_upwards [hd] with ω hω
    intro hw
    exact eventually_cert B (hω hw)
  obtain ⟨l,hl⟩ := he.exists
  have law := quiz_limit (quizzes l) (Cert B V typ l) (cert_tests B V typ l)
  have ev' := law.eventually (lt_mem_nhds hl)
  filter_upwards [eventually_ge_atTop l, ev', ht.eventually_lt_const (sub_pos.mpr hde),hB]
    with n hn hcert ht' hB
  have hcount := cert_count B V typ hn
  have hc : (num pal n (fun F => Cert B V typ l (scaled n F)):ℝ)/coloured pal n ≤
      (num pal n (fun F => V n (tot F)):ℝ)/coloured pal n +
      ((num pal n (fun F => ¬ typ n (tot F)):ℝ)/coloured pal n +
      (num pal n (fun F => ∃ k, B < (tot F k:ℝ)/stretch Limit.alpha n):ℝ)/coloured pal n) := by
    rw [← add_div,← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcount) (Nat.cast_nonneg _)
  linarith only [hc,hcert,ht',hB]

theorem side_share (rare : Rare) (neg : Bool) {q L j : ℕ} (hq : 1 ≤ q) (hL : 3 ≤ L) (hj : 2 ≤ j)
    {b : ℝ} (hb : b < model.real (Side neg q L j)) :
    ∀ᶠ n in atTop, b < (num pal n (fun F => Signed neg q L j n (tot F)):ℝ)/coloured pal n :=
  count_transfer (prepared_few rare q L j hj) (side_input neg hq hL hj) hb

/-- The two events cannot have total probability above one. -/
theorem side_add_le (rare : Rare) {q L j : ℕ} (hq : 1 ≤ q) (hL : 3 ≤ L) (hj : 2 ≤ j) :
    model.real (Side true q L j) + model.real (Side false q L j) ≤ 1 := by
  classical
  by_contra! h
  let e := (model.real (Side true q L j) + model.real (Side false q L j) - 1)/2
  have e0 : 0 < e := by unfold e; linarith
  obtain ⟨n,h1,h2⟩ := ((side_share rare true hq hL hj
    (show model.real (Side true q L j) - e < _ by linarith)).and
    (side_share rare false hq hL hj (show model.real (Side false q L j) - e < _ by
    linarith))).exists
  have p := (coloured_law pal_pos).pp n
  have : (num pal n (fun F => Signed true q L j n (tot F)):ℝ)/coloured pal n +
      (num pal n (fun F => Signed false q L j n (tot F)):ℝ)/coloured pal n ≤ 1 := by
    rw [← add_div,div_le_one p]
    rw [num_eq,num_eq,← tuples_card]
    have d : Disjoint ((tuples pal n).filter (fun F => Signed true q L j n (tot F)))
        ((tuples pal n).filter (fun F => Signed false q L j n (tot F))) := by
      refine disjoint_filter.mpr fun F _ a b => ?_
      simp only [Signed,if_true,Bool.false_eq_true,if_false] at a b
      omega
    rw [← Nat.cast_add,← card_union_of_disjoint d,← filter_or]
    exact_mod_cast card_filter_le _ _
  unfold e at h1 h2
  linarith

/-- Every level above one half is reached up to a small error, with few zeros. -/
theorem level_reached (rare : Rare) {a : ℝ} (h0 : 1/2 < a) (h1 : a < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ q ≥ 1, ∃ L ≥ 3, ∃ j ≥ 2, |model.real (Side true q L j) - a| < ε ∧
      1 - ε < model.real (Side true q L j) + model.real (Side false q L j) :=
  level (side_add_le rare) h0 h1 hε

end Palette

/-! ## The palette of `c` colours -/

def palette (c : ℕ) (hc : 0 < c) : Palette where
  count := c
  pos := hc
  bad n f := @decide (¬ Good c n f) (Classical.propDecidable _)
  supply := by
    have := supply hc
    simpa using this

theorem palette_rare (c : ℕ) (hc : 0 < c) : @Rare (palette c hc) := by
  refine (spoilt_few hc).mono (Eventually.of_forall fun n F _ h => ?_)
  have h' : ¬ @decide (¬ Good c n (tot F)) (Classical.propDecidable _) = false := h
  simp only [decide_eq_false_iff_not,not_not] at h'
  by_contra w
  unfold Spoilt at w
  push_neg at w
  exact h' ⟨F,w,fun _ => rfl⟩

end SignLaws.Colours
