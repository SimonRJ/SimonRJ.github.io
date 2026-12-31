import SignLaws.ColourFew

/-!
# The excluded tuples are rare
-/
noncomputable section
open Real Finset Filter Topology
namespace SignLaws.Colours
open OPAC038 OPAC038.Tilt OPAC038.Tilt.ExactDegree OPAC038.Singletons SignLaws.Growth

variable {N L n m c : ℕ}

/-! ## Rare properties of tuples -/

open scoped Classical in
/-- The number of tuples with a property. -/
def num (c n : ℕ) (B : (Fin c → (ℕ → ℕ)) → Prop) : ℕ := ((tuples c n).filter B).card

theorem num_eq (B : (Fin c → (ℕ → ℕ)) → Prop) [DecidablePred B] :
    num c n B = ((tuples c n).filter B).card := by unfold num; congr

theorem num_le {B : (Fin c → (ℕ → ℕ)) → Prop} (S : Finset (Fin c → (ℕ → ℕ)))
    (h : ∀ F ∈ tuples c n, B F → F ∈ S) : num c n B ≤ S.card := by
  classical
  rw [num_eq]
  exact card_le_card fun F hF => h F (mem_filter.mp hF).1 (mem_filter.mp hF).2

theorem num_mono {A B : (Fin c → (ℕ → ℕ)) → Prop} (h : ∀ F ∈ tuples c n, A F → B F) :
    num c n A ≤ num c n B := by
  classical
  rw [num_eq B]
  exact num_le _ fun F hF a => mem_filter.mpr ⟨hF,h F hF a⟩

theorem num_or (A B : (Fin c → (ℕ → ℕ)) → Prop) :
    num c n (fun F => A F ∨ B F) ≤ num c n A + num c n B := by
  classical
  rw [num_eq A,num_eq B]
  refine (num_le _ fun F hF a => ?_).trans (card_union_le _ _)
  simp only [mem_filter,mem_union]; tauto

theorem num_exists {I : Type} (S : Finset I) (B : I → (Fin c → (ℕ → ℕ)) → Prop) :
    num c n (fun F => ∃ i ∈ S, B i F) ≤ ∑ i ∈ S, num c n (B i) := by
  classical
  simp_rw [num_eq (B _)]
  refine (num_le _ fun F hF a => ?_).trans card_biUnion_le
  obtain ⟨i,hi,b⟩ := a
  exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hF,b⟩⟩

theorem num_all (B : (Fin c → (ℕ → ℕ)) → Prop) : num c n B ≤ coloured c n := by
  rw [← tuples_card]; exact num_le _ fun F h _ => h

/-- The property holds for a share of the tuples that tends to zero. -/
def Few (c : ℕ) (B : ℕ → (Fin c → (ℕ → ℕ)) → Prop) : Prop :=
  Tendsto (fun n => (num c n (B n):ℝ)/coloured c n) atTop (𝓝 0)

theorem few_of {B : ℕ → (Fin c → (ℕ → ℕ)) → Prop} {e : ℕ → ℝ} (h : Tendsto e atTop (𝓝 0))
    (b : ∀ᶠ n in atTop, (num c n (B n):ℝ) ≤ coloured c n * e n) : Few c B := by
  have h' : Tendsto (fun n => |e n|) atTop (𝓝 0) := by simpa using h.abs
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h'
  filter_upwards [b] with n hn
  rcases (Nat.cast_nonneg (α:=ℝ) (coloured c n)).eq_or_lt with z | z
  · rw [← z,div_zero]; exact abs_nonneg _
  · rw [div_le_iff₀ z,mul_comm]
    exact hn.trans (mul_le_mul_of_nonneg_left (le_abs_self _) z.le)

theorem Few.mono {A B : ℕ → (Fin c → (ℕ → ℕ)) → Prop} (h : Few c B)
    (s : ∀ᶠ n in atTop, ∀ F ∈ tuples c n, A n F → B n F) : Few c A := by
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h
  filter_upwards [s] with n hn
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (num_mono hn)) (Nat.cast_nonneg _)

theorem Few.or {A B : ℕ → (Fin c → (ℕ → ℕ)) → Prop} (a : Few c A) (b : Few c B) :
    Few c (fun n F => A n F ∨ B n F) := by
  have s := a.add b
  rw [add_zero] at s
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity)
    (Eventually.of_forall fun n => ?_) s
  beta_reduce
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast num_or _ _) (Nat.cast_nonneg _)

theorem few_exists {I : Type} [Fintype I] {B : I → ℕ → (Fin c → (ℕ → ℕ)) → Prop}
    (h : ∀ i, Few c (B i)) : Few c (fun n F => ∃ i, B i n F) := by
  have s := tendsto_finset_sum univ fun i (_ : i ∈ univ) => h i
  rw [sum_const_zero] at s
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity)
    (Eventually.of_forall fun n => ?_) s
  beta_reduce
  rw [← sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have := num_exists (n:=n) univ (fun i => B i n)
  simp only [mem_univ,true_and] at this
  exact_mod_cast this

/-! ## The tests -/

theorem power_step (d e : ℕ) (he : e = d+1) {A f P κ C x y s : ℝ} (fp : 0 < f) (kp : 0 < κ) (xp : 0 < x)
    (yp : 0 < y) (C0 : 0 ≤ C) (h1 : A*f ≤ P) (h2 : P*x^e ≤ 1)
    (h3 : κ/y^d ≤ C*f) (h4 : y ≤ s*x) : A ≤ C*(s^d/κ/x) := by
  subst he
  have a := (mul_le_mul_of_nonneg_right h1 (pow_pos xp (d+1)).le).trans h2
  rw [div_le_iff₀ (pow_pos yp d)] at h3
  have b := h3.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ yp.le h4 d) (mul_nonneg C0 fp.le))
  have c := (mul_le_mul_of_nonneg_left a kp.le).trans ((mul_one κ).le.trans b)
  have q : 0 < f*x^d := by positivity
  have e : A*κ*x ≤ C*s^d := by
    apply le_of_mul_le_mul_right _ q
    rw [mul_pow] at c
    refine le_trans (le_of_eq ?_) (c.trans (le_of_eq ?_))
    · rw [pow_succ]; ring
    · ring
  rw [div_div,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [e]

theorem scale_near (c : ℕ) : ∀ᶠ n : ℕ in atTop,
    |(n:ℝ) - (c+1)*(Limit.alpha^2*(lengthScale (n/(c+1)):ℝ)^2)| ≤
      7*((c:ℝ)+1)*(lengthScale (n/(c+1))*√(lengthScale (n/(c+1)):ℝ)) := by
  filter_upwards [(mean_top c.succ_pos).eventually (eventually_ge_atTop 1)] with n hn
  set m := n/(c+1)
  have L1 : (1:ℝ) ≤ lengthScale m := by exact_mod_cast length_positive (by omega : 0 < m)
  have a1 := Saddle.alpha_bounds.1
  have a2 := Saddle.alpha_bounds.2
  change 1 ≤ Limit.alpha at a1
  change Limit.alpha ≤ 36/25 at a2
  have ap : 0 < Limit.alpha := by linarith
  obtain ⟨lo,hi⟩ := length_bounds m
  set l := (lengthScale m:ℝ)
  have w0 := Real.sqrt_nonneg (m:ℝ)
  have ws : √(m:ℝ)^2 = m := Real.sq_sqrt (Nat.cast_nonneg _)
  rw [div_le_iff₀ ap] at lo
  have hi' : l*Limit.alpha ≤ √(m:ℝ)+Limit.alpha := by
    have := mul_le_mul_of_nonneg_right hi.le ap.le
    rwa [add_mul,div_mul_cancel₀ _ ap.ne',one_mul] at this
  have b1 : (m:ℝ) ≤ Limit.alpha^2*l^2 := by
    have := pow_le_pow_left₀ w0 lo 2
    rw [ws,mul_pow] at this; linarith only [this]
  have b2 : Limit.alpha^2*l^2 ≤ m+7*l := by
    have := pow_le_pow_left₀ (by positivity) hi' 2
    have A : Limit.alpha^2 ≤ 21/10 := by nlinarith only [a1,a2]
    have t : Limit.alpha*√(m:ℝ) ≤ 21/10*l := by
      nlinarith only [mul_le_mul_of_nonneg_left lo ap.le,mul_le_mul_of_nonneg_right A (by linarith : 0 ≤ l)]
    nlinarith only [this,ws,t,A,L1]
  have n1 : ((c:ℝ)+1)*m ≤ n := by exact_mod_cast Nat.mul_div_le n (c+1)
  have n2 : (n:ℝ) ≤ ((c:ℝ)+1)*(m+1) := by exact_mod_cast (Nat.lt_mul_div_succ n c.succ_pos).le
  have c1 : (0:ℝ) < (c:ℝ)+1 := by positivity
  have r : l ≤ l*√l := le_mul_of_one_le_right (by linarith) (Real.one_le_sqrt.mpr L1)
  have r' := mul_le_mul_of_nonneg_left r c1.le
  have p1 := mul_le_mul_of_nonneg_left b1 c1.le
  have p2 := mul_le_mul_of_nonneg_left b2 c1.le
  have p3 := mul_le_mul_of_nonneg_left L1 c1.le
  rw [abs_le]
  constructor <;> nlinarith only [r',p1,p2,p3,n1,n2]

/-- Failures cost one more power of the size than an exact total size. -/
theorem powers : ∃ d : ℕ, (∀ (c : ℕ) (K : ℝ), 0 ≤ K → ∃ κ : ℝ, 0 < κ ∧ ∃ L₀ : ℕ, ∀ L N m : ℕ,
      L₀ ≤ L → 4*L^2 ≤ N → |(m:ℝ) - (c+1)*(Limit.alpha^2*(L:ℝ)^2)| ≤ K*(L*√(L:ℝ)) →
      κ/((m:ℝ)+1)^d ≤ cwt (c+1) L N m) ∧
    ∀ {ι : Type} [Fintype ι] {m N L : ℕ} (_ : m ≤ N) (_ : 0 < L) (a : ι → Fin m → ℝ)
      (_ : ∀ j i, |a j i| ≤ 1/2),
      (∑ x ∈ univ.filter (fun x : Box N => fails L (family (padded a)) (decode x) = true),
        law L x) * ((m:ℝ)+1)^(d+1) ≤ 1 :=
  ⟨4096,cwt_lower,fun h hL a ha => fail_prob h hL a ha⟩

theorem tests_few {ι : ℕ → Type} [∀ m, Fintype (ι m)] (a : ∀ m, ι m → Fin m → ℝ)
    (ha : ∀ m j i, |a m j i| ≤ 1/2) (i : Fin (c+1)) :
    Few (c+1) (fun n F => fails (lengthScale (n/(c+1))) (family (padded (a (n/(c+1))))) (F i) = true) := by
  obtain ⟨d,lower,prob⟩ := powers
  obtain ⟨κ,kp,L₀,low⟩ := lower c (7*((c:ℝ)+1)) (by positivity)
  have mean := mean_top (c:=c+1) c.succ_pos
  refine few_of (e:=fun n => ((c:ℝ)+1)^d/κ/(((n/(c+1):ℕ):ℝ)+1)) ?_ ?_
  · exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.comp mean))
  filter_upwards [scale_near c,(length_atTop.comp mean).eventually (eventually_ge_atTop L₀),
    mean.eventually (eventually_gt_atTop 0)] with n near big mp
  set m := n/(c+1) with hm
  have L0 := length_positive mp
  let N := 4*(lengthScale m)^2+n
  have mn : m ≤ N := (Nat.div_le_self n (c+1)).trans (Nat.le_add_left _ _)
  have h1 := count_law (N:=N) L0 (Nat.le_add_left n _) i
    (fails (lengthScale m) (family (padded (a m))))
  have h2 := prob mn L0 (a m) (ha m)
  have h3 := low (lengthScale m) N n big (Nat.le_add_right _ _) near
  have Zp : 0 < Z (lengthScale m) N := by
    rw [Z_eq]; exact prodZ_pos (by positivity) N
  have fp : 0 < Z (lengthScale m) N^(c+1)*exp (-((n:ℝ)/lengthScale m)) :=
    mul_pos (pow_pos Zp _) (exp_pos _)
  have h4 : (n:ℝ)+1 ≤ ((c:ℝ)+1)*((m:ℝ)+1) := by
    have : n+1 ≤ (c+1)*(m+1) := Nat.lt_mul_div_succ n c.succ_pos
    exact_mod_cast this
  have xp : (0:ℝ) < (m:ℝ)+1 := by positivity
  have yp : (0:ℝ) < (n:ℝ)+1 := by positivity
  rw [num_eq]
  exact power_step d (d+1) rfl fp kp xp yp (Nat.cast_nonneg _) h1 h2 h3 h4

/-! ## Large multiplicities -/

def bump (k r : ℕ) (s : ℕ → ℕ) (j : ℕ) : ℕ := s j + if j = k then r else 0

theorem weight_bump {k N : ℕ} (hk : 0 < k) (h : k ≤ N) (r : ℕ) (s : ℕ → ℕ) :
    weight N (bump k r s) = weight N s + k*r := by
  have e : ∀ N, weight N (bump k r s) = weight N s + if k ≤ N then k*r else 0 := by
    intro N
    induction N with
    | zero => simp [weight,total,show ¬ k ≤ 0 by omega]
    | succ N ih =>
      have t (g : ℕ → ℕ) : weight (N+1) g = weight N g + (N+1)*g (N+1) := rfl
      rw [t,t,ih]
      unfold bump
      rcases lt_trichotomy k (N+1) with q | q | q
      · rw [if_pos (by omega),if_neg (by omega),if_pos (by omega)]; ring
      · subst q; rw [if_neg (by omega),if_pos rfl,if_pos le_rfl]; ring
      · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]; ring
  rw [e,if_pos h]

theorem profile_bump {k : ℕ} (hk : 0 < k) (r : ℕ) (s : ℕ → ℕ) :
    Profile (m+k*r) (bump k r s) ↔ Profile m s := by
  constructor
  · intro h
    have z : s 0 = 0 := by have := h.1; unfold bump at this; omega
    let N := m+k*r+k
    have v (j : ℕ) (hj : N < j) : s j = 0 := by
      have := h.2.1 j (by omega); unfold bump at this; omega
    have w := weight_self N s z v
    have u := profile_ext (weight_self N (bump k r s) h.1 fun j hj => h.2.1 j (by omega)) h
    rw [weight_bump hk (by omega)] at u
    rwa [show weight N s = m by omega] at w
  · intro h
    let N := m+k*r+k
    have w := weight_self N (bump k r s) (by unfold bump; rw [h.1,if_neg (by omega)])
      (fun j hj => by unfold bump; rw [h.2.1 j (by omega),if_neg (by omega)])
    have u := profile_ext (weight_self N s h.1 fun j hj => h.2.1 j (by omega)) h
    rwa [weight_bump hk (by omega),u] at w

def up (i : Fin c) (k r : ℕ) (F : Fin c → (ℕ → ℕ)) : Fin c → (ℕ → ℕ) :=
  Function.update F i (bump k r (F i))

theorem up_mem (i : Fin c) {k : ℕ} (hk : 0 < k) (r : ℕ) (F : Fin c → (ℕ → ℕ)) :
    up i k r F ∈ tuples c (m+k*r) ↔ F ∈ tuples c m := by
  rw [mem_tuples,mem_tuples,← profile_bump (m:=m) hk r (fun j => ∑ x, F x j)]
  have : (fun j => ∑ x, up i k r F x j) = bump k r (fun j => ∑ x, F x j) := by
    funext j
    have e (x : Fin c) : up i k r F x j = F x j + if x = i then (if j = k then r else 0) else 0 := by
      unfold up
      by_cases q : x = i
      · subst q; rw [Function.update_self,if_pos rfl]; rfl
      · rw [Function.update_of_ne q,if_neg q,add_zero]
    simp_rw [e]
    rw [sum_add_distrib,sum_ite_eq' univ i,if_pos (mem_univ i)]
    rfl
  rw [this]

/-- The tuples in which one multiplicity has a given lower bound. -/
theorem large_card (i : Fin c) {k : ℕ} (hk : 0 < k) (r : ℕ) :
    num c (m+k*r) (fun F => r ≤ F i k) = coloured c m := by
  classical
  rw [num_eq,← tuples_card]
  have e : (tuples c (m+k*r)).filter (fun F => r ≤ F i k) = (tuples c m).image (up i k r) := by
    ext F
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨h,l⟩
      let G := Function.update F i (fun j => F i j - if j = k then r else 0)
      have g : up i k r G = F := by
        unfold up G
        rw [Function.update_self,Function.update_idem]
        refine Function.update_eq_iff.mpr ⟨?_,fun _ _ => rfl⟩
        funext j
        unfold bump
        by_cases q : j = k
        · subst q; simp only [if_true]; omega
        · simp [q]
      exact ⟨G,(up_mem i hk r G).mp (g ▸ h),g⟩
    · rintro ⟨G,h,rfl⟩
      refine ⟨(up_mem i hk r G).mpr h,?_⟩
      unfold up bump
      simp
  rw [e]
  refine card_image_of_injective _ fun F G h => ?_
  funext x j
  have a := congrFun (congrFun h x) j
  unfold up bump at a
  by_cases q : x = i
  · subst q; simp only [Function.update_self] at a; omega
  · rwa [Function.update_of_ne q,Function.update_of_ne q] at a

theorem size_le {F : Fin c → (ℕ → ℕ)} (h : F ∈ tuples c n) (i : Fin c) (k : ℕ) :
    k*F i k ≤ n := by
  have p := mem_tuples.mp h
  have a : F i k ≤ ∑ x, F x k := single_le_sum (f:=fun x => F x k) (fun _ _ => Nat.zero_le _) (mem_univ i)
  refine (Nat.mul_le_mul_left k a).trans ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  by_cases q : k ≤ n
  · have := total_ge n (fun j => j*∑ x, F x j) k hk q
    exact this.trans p.2.2.le
  · have := p.2.1 k (by omega)
    beta_reduce at this
    rw [this]; simp

theorem ones_few (hc : 0 < c) (i : Fin c) : Few c (fun _ F => F i 1 = 0) := by
  have lw := coloured_law hc
  have r := lw.ratio (j:=fun _ => 1) (x:=0) (by
    have := (tendsto_const_nhds (x:=((1:ℕ):ℝ))).div_atTop Limit.grow_sqrt
    exact this)
  have e : Tendsto (fun n => 1-(coloured c (n-1):ℝ)/coloured c n) atTop (𝓝 0) := by
    simpa using r.const_sub 1
  refine few_of e ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have p := lw.pp n
  rw [mul_sub,mul_one,mul_div_cancel₀ _ p.ne']
  have a := large_card (m:=n-1) i one_pos 1
  rw [show n-1+1*1 = n by omega,num_eq] at a
  have b := filter_card_add_filter_neg_card_eq_card (s:=tuples c n) (fun F => 1 ≤ F i 1)
  rw [a,tuples_card] at b
  have d : num c n (fun F => F i 1 = 0) ≤
      ((tuples c n).filter (fun F => ¬ 1 ≤ F i 1)).card :=
    num_le _ fun F h t => mem_filter.mpr ⟨h,by omega⟩
  have b' : (coloured c (n-1):ℝ)+((tuples c n).filter (fun F => ¬ 1 ≤ F i 1)).card =
      coloured c n := by exact_mod_cast b
  have d' : (num c n (fun F => F i 1 = 0):ℝ) ≤
      ((tuples c n).filter (fun F => ¬ 1 ≤ F i 1)).card := by exact_mod_cast d
  linarith only [b',d']

theorem num_none {B : (Fin c → (ℕ → ℕ)) → Prop} (h : ∀ F ∈ tuples c n, ¬ B F) :
    num c n B = 0 :=
  Nat.eq_zero_of_le_zero ((num_le ∅ fun F hF b => absurd b (h F hF)).trans card_empty.le)

theorem over_card (i : Fin c) {l B : ℝ} (hl : 0 < l) (hB : 0 ≤ B)
    (rat : ∀ j : ℕ, j ≤ n → (coloured c (n-j):ℝ) ≤ coloured c n*(2*exp (-(2/3*(j:ℝ)/l)))) (k : ℕ) :
    (num c n (fun F => B < (k:ℝ)*F i k):ℝ) ≤ coloured c n*(2*exp (-(2/3*B/l))) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [num_none fun F _ => by simp [hB]]; simp; positivity
  have kr : (0:ℝ) < k := by exact_mod_cast hk
  let r := ⌊B/k⌋₊+1
  have hr : B < k*r := by
    have := Nat.lt_floor_add_one (B/k)
    rw [div_lt_iff₀ kr] at this
    unfold r; push_cast; linarith only [this]
  have sub : num c n (fun F => B < (k:ℝ)*F i k) ≤ num c n (fun F => r ≤ F i k) := by
    refine num_mono fun F _ h => ?_
    rw [mul_comm,← div_lt_iff₀ kr] at h
    exact Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).mpr h)
  refine (Nat.cast_le.mpr sub).trans ?_
  by_cases q : k*r ≤ n
  · have a := large_card (m:=n-k*r) i hk r
    rw [Nat.sub_add_cancel q] at a
    rw [a]
    refine (rat _ q).trans ?_
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (neg_le_neg ?_)) (by norm_num)) (Nat.cast_nonneg _)
    apply div_le_div_of_nonneg_right _ hl.le
    push_cast; linarith only [hr]
  · rw [num_none fun F h t => q ((Nat.mul_le_mul_left k t).trans (size_le h i k))]
    simp; positivity

theorem spikes_few (hc : 0 < c) (i : Fin c) {b : ℝ} (hb : 0 < b) (K : ℕ → ℕ)
    (hK : Tendsto (fun n => (K n:ℝ)*(2*exp (-(2/3*b*log ((n/c:ℕ):ℝ))))) atTop (𝓝 0)) :
    Few c (fun n F => ∃ k, k ≤ K n ∧ lengthScale (n/c)*log ((n/c:ℕ):ℝ)*b < (k:ℝ)*F i k) := by
  have k0 : Tendsto (fun n => ((K n:ℝ)+1)*(2*exp (-(2/3*b*log ((n/c:ℕ):ℝ))))) atTop (𝓝 0) := by
    have l : Tendsto (fun n : ℕ => 2/3*b*log ((n/c:ℕ):ℝ)) atTop atTop :=
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (mean_top hc))).const_mul_atTop
        (by positivity)
    have e := (Real.tendsto_exp_neg_atTop_nhds_zero.comp l).const_mul 2
    have := hK.add e
    simp only [mul_zero,add_zero] at this
    exact this.congr fun n => by simp only [Function.comp]; ring
  refine few_of k0 ?_
  filter_upwards [(coloured_law hc).upper_scale,(mean_top hc).eventually (eventually_gt_atTop 0)]
    with n rat mp
  have L0 : (0:ℝ) < lengthScale (n/c) := by exact_mod_cast length_positive mp
  have lg := Real.log_natCast_nonneg (n/c)
  have each := over_card (n:=n) i L0 (by positivity : 0 ≤ lengthScale (n/c)*log ((n/c:ℕ):ℝ)*b) rat
  have e : 2/3*(lengthScale (n/c)*log ((n/c:ℕ):ℝ)*b)/lengthScale (n/c) =
      2/3*b*log ((n/c:ℕ):ℝ) := by field_simp; ring
  rw [e] at each
  have sub := (num_mono (c:=c) (n:=n) (B:=fun F => ∃ k ∈ range (K n+1),
      lengthScale (n/c)*log ((n/c:ℕ):ℝ)*b < (k:ℝ)*F i k)
    (fun F _ (h : ∃ k, k ≤ K n ∧ lengthScale (n/c)*log ((n/c:ℕ):ℝ)*b < (k:ℝ)*F i k) => by
      obtain ⟨k,a,b⟩ := h
      exact ⟨k,mem_range.mpr (by omega),b⟩)).trans (num_exists _ _)
  refine (Nat.cast_le.mpr sub).trans ?_
  push_cast
  refine (sum_le_sum fun k _ => each k).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

/-! ## The good tuples -/

/-- Some colour of the tuple fails its tests. -/
def Spoilt (c n : ℕ) (F : Fin c → (ℕ → ℕ)) : Prop := ∃ i, ¬ Fit (n/c) (F i)

theorem spoilt_few (hc : 0 < c) : Few c (Spoilt c) := by
  classical
  obtain ⟨c,rfl⟩ : ∃ d, c = d+1 := ⟨c-1,by omega⟩
  have mean := mean_top (c:=c+1) c.succ_pos
  have lg : Tendsto (fun n : ℕ => log ((n/(c+1):ℕ):ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp mean)
  refine few_exists fun i => ?_
  have k1 : Tendsto (fun n => ((n:ℕ):ℝ)*(2*exp (-(2/3*3*log ((n/(c+1):ℕ):ℝ))))) atTop (𝓝 0) := by
    have t : Tendsto (fun n : ℕ => (4*((c:ℝ)+1))/((n/(c+1):ℕ):ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp mean)
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ t
    filter_upwards [mean.eventually (eventually_ge_atTop 1)] with n hn
    set m := n/(c+1)
    have mp : (1:ℝ) ≤ m := by exact_mod_cast hn
    have e : exp (-(2/3*3*log (m:ℝ))) = 1/(m:ℝ)^2 := by
      rw [show 2/3*3*log (m:ℝ) = log ((m:ℝ)^2) by rw [Real.log_pow]; push_cast; ring,
        Real.exp_neg,Real.exp_log (by positivity),one_div]
    have nu : (n:ℝ) ≤ ((c:ℝ)+1)*(m+1) := by exact_mod_cast (Nat.lt_mul_div_succ n c.succ_pos).le
    rw [e,le_div_iff₀ (by linarith)]
    have : (n:ℝ)*(2*(1/(m:ℝ)^2))*m = 2*n/m := by field_simp; ring
    rw [this,div_le_iff₀ (by linarith)]
    have c1 : (0:ℝ) ≤ (c:ℝ)+1 := by positivity
    nlinarith only [nu,mul_le_mul_of_nonneg_left mp c1]
  have k2 : Tendsto (fun n => ((4*10^10:ℕ):ℝ)*(2*exp (-(2/3*(1/10^6)*log ((n/(c+1):ℕ):ℝ)))))
      atTop (𝓝 0) := by
    have e := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp (lg.const_mul_atTop
      (by norm_num : (0:ℝ) < 2/3*(1/10^6)))).const_mul 2).const_mul ((4*10^10:ℕ):ℝ)
    simpa only [mul_zero] using e
  refine (((ones_few c.succ_pos i).or ((tests_few grid grid_bound i).or
    (tests_few amplified amplified_legal i))).or
    ((spikes_few c.succ_pos i (by norm_num : (0:ℝ) < 3) (fun n => n) k1).or
      (spikes_few c.succ_pos i (by norm_num : (0:ℝ) < 1/10^6) (fun _ => 4*10^10) k2))).mono ?_
  refine Eventually.of_forall fun n F hF bad => ?_
  by_contra w
  push_neg at w
  obtain ⟨⟨a1,a2,a3⟩,a4,a5⟩ := w
  apply bad
  have p := mem_tuples.mp hF
  refine ⟨sum_eq_zero_iff.mp p.1 i (mem_univ i),(good_iff grid _ _).mpr ⟨by omega,?_⟩,
    (good_iff amplified _ _).mpr ⟨by omega,?_⟩,fun k => ?_,fun k hk => ?_⟩
  · exact (no_fail _ _).mp (Bool.eq_false_iff.mpr a2)
  · exact (no_fail _ _).mp (Bool.eq_false_iff.mpr a3)
  · by_cases h : k ≤ n
    · refine (a4 k h).trans (le_of_eq (by ring))
    · have : F i k = 0 := sum_eq_zero_iff.mp (p.2.1 k (by omega)) i (mem_univ i)
      rw [this]
      have := Real.log_natCast_nonneg (n/(c+1))
      simp; positivity
  · refine (a5 k hk).trans (le_of_eq (by ring))

end SignLaws.Colours
