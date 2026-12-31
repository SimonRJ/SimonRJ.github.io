import SignLaws.HookGen
import SignLaws.Alternate

/-!
# Limit points inside the triangle

There is a constant `δ > 0` such that for infinitely many `n` some irreducible
character of `S_n` is zero on at least a quarter of the classes, positive on at
least a share `δ` of the classes, and negative on at least a share `δ`.
-/
noncomputable section
open Equiv Finset Filter Topology OPAC038 OPAC038.Fermion OPAC038.FrobeniusPoly
open OPAC038.SignCharacter OPAC038.CycleWeights OPAC038.Limit OPAC038.Singletons OPAC038.SignRow
open scoped Classical
namespace SignLaws.Interior
open SignLaws.Hook SignLaws.HookGen SignLaws.Sup

theorem D_indep {r r' n i : ℕ} (h : i ≤ r) (h' : i ≤ r') {f : ProfileFn}
    (hf : OPAC038.Profile n f) : D r n i f = D r' n i f := by
  induction n using Nat.strong_induction_on generalizing i f with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with h0|h0
    · subst h0; rw [D_zero,D_zero]
    obtain ⟨k,g,k1,kn,hg,rfl⟩ := cases_add h0 hf
    rw [D_add k1 kn h hg,D_add k1 kn h' hg,ih _ (by omega) h h' hg,
      ih _ (by omega) (by omega) (by omega) hg]

/-- The hook value, without the auxiliary rank. -/
def H (n i : ℕ) (f : ProfileFn) : ℤ := D i n i f
def num (n i : ℕ) (P : ℤ → Prop) : ℕ := #{f ∈ rows n | P (H n i f)}

theorem nz_eq {r n i : ℕ} (h : i ≤ r) : nz r n i = num n i (· ≠ 0) := by
  unfold nz num H
  congr 1
  ext f
  simp only [mem_filter]
  exact and_congr_right fun hf => by rw [D_indep h le_rfl (CycleWeights.mem.mp hf)]

/-! ### A family of hooks with not too many and not too few zeros -/

theorem family : ∃ N₁ : ℕ, ∀ N ≥ N₁, ∃ n i, N ≤ n ∧ i < n ∧ p n < 5*num n i (· ≠ 0) ∧
    ∀ j, 4*num (n+2*j) (i+j) (· ≠ 0) ≤ 3*p (n+2*j) := by
  obtain ⟨N₁,big⟩ := eventually_atTop.mp ((odds_lower (δ:=1/100) (by norm_num)).and
    (next_p (δ:=1/100) (by norm_num)))
  refine ⟨N₁+1,fun N hN => ?_⟩
  let Q (t : ℕ) : Prop := ∃ n i, N ≤ n ∧ n = 2*i+1+t ∧ p n < 5*num n i (· ≠ 0)
  have ex : ∃ t, Q t := by
    refine ⟨N-1,N,0,le_rfl,by omega,?_⟩
    rw [← nz_eq (r:=0) le_rfl,first]
    have := positive_p N
    have : 0 < p N := by exact_mod_cast this
    omega
  set t := Nat.find ex with ht
  obtain ⟨n,i,h1,h2,h3⟩ : Q t := Nat.find_spec ex
  have low (s : ℕ) (hs : s < t) (n i : ℕ) (h : N ≤ n) (e : n = 2*i+1+s) :
      5*num n i (· ≠ 0) ≤ p n := by
    by_contra q
    exact Nat.find_min ex hs ⟨n,i,h,e,by omega⟩
  refine ⟨n,i,h1,by omega,h3,fun j => ?_⟩
  obtain ⟨n',e1⟩ : ∃ n', n' = n+2*j := ⟨_,rfl⟩
  obtain ⟨i',e2⟩ : ∃ i', i' = i+j := ⟨_,rfl⟩
  have e : n' = 2*i'+1+t := by omega
  have hn : N ≤ n' := by omega
  rw [← e1,← e2]
  clear_value t
  clear e1 e2 h1 h2 h3
  obtain ⟨o,q⟩ := big n' (by omega)
  have o' := odds_upper n'
  have pn := positive_p n'
  suffices (num n' i' (· ≠ 0):ℝ) ≤ 3/4*p n' by
    have : 4*(num n' i' (· ≠ 0):ℝ) ≤ 3*p n' := by linarith
    exact_mod_cast this
  have o'' : 2*(odds n':ℝ) ≤ p n' := by exact_mod_cast o'
  rcases t with _|_|t
  · have h := middle (r:=i') le_rfl (show 2*i'+1 = n' by omega)
    rw [nz_eq le_rfl] at h
    have : (num n' i' (· ≠ 0):ℝ)+odds n' ≤ p n' := by exact_mod_cast h
    linarith
  · have h := beside (r:=i'+1) le_rfl (show 2*i'+2 = n' by omega)
    rw [nz_eq (by omega),nz_eq le_rfl] at h
    have a := low 0 (by omega) (n'+1) (i'+1) (by omega) (by omega)
    have h : (num n' i' (· ≠ 0):ℝ) ≤ num (n'+1) (i'+1) (· ≠ 0)+odds n' := by exact_mod_cast h
    have a : 5*(num (n'+1) (i'+1) (· ≠ 0):ℝ) ≤ p (n'+1) := by exact_mod_cast a
    linarith
  · have h := step (r:=i'+1) (n:=n') (i:=i') le_rfl
    rw [nz_eq (by omega),nz_eq le_rfl,nz_eq le_rfl] at h
    have a := low (t+1) (by omega) (n'+1) (i'+1) (by omega) (by omega)
    have b := low t (by omega) n' (i'+1) (by omega) (by omega)
    have h : (num n' i' (· ≠ 0):ℝ) ≤ num (n'+1) (i'+1) (· ≠ 0)+num n' (i'+1) (· ≠ 0) := by
      exact_mod_cast h
    have a : 5*(num (n'+1) (i'+1) (· ≠ 0):ℝ) ≤ p (n'+1) := by exact_mod_cast a
    have b : 5*(num n' (i'+1) (· ≠ 0):ℝ) ≤ p n' := by exact_mod_cast b
    linarith

/-! ### The argument for one base class -/

/-- The value of the hook after adding many parts 1 and 2. -/
def val (n i m : ℕ) (a b : ℕ) (f : ProfileFn) : ℤ :=
  H (n+2*a+4*b) (i+a+2*b) (more (2*(2*m+a)) (2*(m+b)) f)

theorem val_profile {n m : ℕ} (hn : 8*m ≤ n) (a b : ℕ) {f : ProfileFn}
    (hf : OPAC038.Profile (n-8*m) f) :
    OPAC038.Profile (n+2*a+4*b) (more (2*(2*m+a)) (2*(m+b)) f) := by
  have := more_profile (2*(2*m+a)) (2*(m+b)) hf
  convert this using 1; omega

theorem one_class {n i m : ℕ} (hm : 1 ≤ m) (hn : 8*m < n) {f : ProfileFn}
    (hf : OPAC038.Profile (n-8*m) f) {S : ℝ}
    (hS : ∀ β : ℝ, ∏ q ∈ Icc 1 (n-8*m), unit (q*β)^f q ≤ S) (h0 : val n i m 0 0 f ≠ 0)
    (hi : i < n) (T : Finset ℕ) (L : ℕ) (hT : ∀ d ∈ T, d < L) {s : ℕ → ℝ}
    (hs : ∀ j, s j = 1 ∨ s j = -1)
    (hA : ∀ d ∈ T, ∀ q < 3, 0 ≤ s (4*d+q)*(val n i m (4*d+q) 0 f:ℝ))
    (hB : ∀ d ∈ T, ∀ q < 2, 0 ≤ s (2*(2*d+q))*(val n i m 0 (2*d+q) f:ℝ)) :
    1 ≤ (4^(3*m)*(((n+8*L+1:ℕ):ℝ)*S))^2*
      Real.exp (-∑ d ∈ T, 2*(m:ℝ)/(2*m+2*d+1)) := by
  obtain ⟨J,c,v,w,h1,h2,h3⟩ := representation (r:=n+8*L) (n₀:=n-8*m) (i₀:=i) (k₀:=2*m) (m₀:=m)
    (by omega) (by omega) (by omega) hm hf hS
  have rep (a b : ℕ) (hab : 2*a+4*b ≤ 8*L) : (val n i m a b f:ℝ) =
      (-4)^(2*m+a+(m+b))*∑ j ∈ J, c j*v j^(2*m+a)*w j^(m+b) := by
    have h := h3 a b (by omega) (by omega)
    have e : n-8*m+2*(2*(m+b))+2*(2*m+a) = n+2*a+4*b := by omega
    rw [e] at h
    rw [← h]; unfold val H
    rw [D_indep (r:=i+a+2*b) (r':=n+8*L) le_rfl (by omega) (val_profile hn.le a b hf)]
  let F (a b : ℕ) : ℝ := ∑ j ∈ J, c j*v j^(2*m+a)*w j^(m+b)
  have key := Alternate.small h1 h2 hm (F:=F) (fun _ _ => rfl) (e:=(-1)^(3*m))
    (neg_one_pow_eq_or ℝ (3*m)) hs T
    (fun d hd q hq => by
      have a := hA d hd q hq
      have := hT d hd
      rw [rep _ _ (by omega)] at a
      have e : (-4:ℝ)^(2*m+(4*d+q)+(m+0)) = 4^(3*m+(4*d+q))*((-1)^(3*m)*(-1)^(4*d+q)) := by
        rw [← pow_add,← mul_pow]; norm_num; congr 1; ring
      rw [e] at a
      have p4 : (0:ℝ) < 4^(3*m+(4*d+q)) := by positivity
      have : 0 ≤ (4:ℝ)^(3*m+(4*d+q))*((-1)^(3*m)*(-1)^(4*d+q)*s (4*d+q)*F (4*d+q) 0) := by
        refine a.trans (le_of_eq ?_); simp only [F]; ring
      exact nonneg_of_mul_nonneg_right this p4)
    (fun d hd q hq => by
      have a := hB d hd q hq
      have := hT d hd
      rw [rep _ _ (by omega)] at a
      have e : (-4:ℝ)^(2*m+0+(m+(2*d+q))) = 4^(3*m+(2*d+q))*((-1)^(3*m)*(-1)^(2*d+q)) := by
        rw [← pow_add,← mul_pow]; norm_num; congr 1; ring
      rw [e] at a
      have p4 : (0:ℝ) < 4^(3*m+(2*d+q)) := by positivity
      have : 0 ≤ (4:ℝ)^(3*m+(2*d+q))*((-1)^(3*m)*(-1)^(2*d+q)*s (2*(2*d+q))*F 0 (2*d+q)) := by
        refine a.trans (le_of_eq ?_); simp only [F]; ring
      exact nonneg_of_mul_nonneg_right this p4)
  have v0 := rep 0 0 (by omega)
  have one : (1:ℝ) ≤ (4^(3*m))^2*F 0 0^2 := by
    have a : (1:ℝ) ≤ |(val n i m 0 0 f:ℝ)| := by exact_mod_cast Int.one_le_abs h0
    rw [v0,abs_mul,abs_pow] at a
    have e : |(-4:ℝ)|^(2*m+0+(m+0)) = 4^(3*m) := by
      rw [abs_neg,abs_of_pos (by norm_num)]; congr 1; ring
    rw [e] at a
    calc (1:ℝ) = 1^2 := by norm_num
      _ ≤ (4^(3*m)*|F 0 0|)^2 := pow_le_pow_left₀ zero_le_one a 2
      _ = _ := by rw [mul_pow,sq_abs]
  refine one.trans ((mul_le_mul_of_nonneg_left key (by positivity)).trans (le_of_eq ?_))
  ring

/-! ### Counting -/

theorem weights {L m : ℕ} (hm : 1 ≤ m) :
    (m:ℝ)*Real.log ((L+1)/2) ≤ ∑ d ∈ range (L*m), 2*(m:ℝ)/(2*m+2*d+1) := by
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h := Cosum.harmonic_low (q:=m+1) (T:=m+1+L*m) (by omega) (by omega)
  have a : Real.log ((L+1)/2) ≤ Real.log (((m+1+L*m:ℕ):ℝ)/((m+1:ℕ):ℝ)) := by
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    push_cast
    have : (0:ℝ) ≤ L*(m-1) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    nlinarith
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left] at h
  refine (mul_le_mul_of_nonneg_left (a.trans h) (by linarith)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun d _ => ?_
  have d0 : (0:ℝ) ≤ d := Nat.cast_nonneg d
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast; nlinarith

theorem pull {n i m : ℕ} (hn : 8*m ≤ n) (a b : ℕ) (P : ℤ → Prop) :
    #{f ∈ rows (n-8*m) | P (val n i m a b f)} ≤ num (n+2*(a+2*b)) (i+(a+2*b)) P := by
  refine card_le_card_of_injOn (more (2*(2*m+a)) (2*(m+b))) (fun f hf => ?_) (more_inj _ _).injOn
  obtain ⟨h1,h2⟩ := mem_filter.mp (mem_coe.mp hf)
  have h := val_profile hn a b (CycleWeights.mem.mp h1)
  unfold val at h2
  have e1 : n+2*(a+2*b) = n+2*a+4*b := by ring
  have e2 : i+(a+2*b) = i+a+2*b := by ring
  rw [e1,e2]
  exact mem_coe.mpr (mem_filter.mpr ⟨CycleWeights.mem.mpr h,h2⟩)

theorem push_back {n i m : ℕ} (hn : 8*m ≤ n) (P : ℤ → Prop) :
    num n i P + p (n-8*m) ≤ #{f ∈ rows (n-8*m) | P (val n i m 0 0 f)} + p n := by
  set u := more (2*(2*m+0)) (2*(m+0)) with hu
  have im : (rows (n-8*m)).image u ⊆ rows n := by
    intro g hg
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hg
    exact CycleWeights.mem.mpr (val_profile hn 0 0 (CycleWeights.mem.mp hf))
  have c1 : #((rows (n-8*m)).image u) = p (n-8*m) := by
    rw [card_image_of_injective _ (more_inj _ _),card_rows]
  have c2 := card_sdiff_add_card_eq_card im
  rw [c1,card_rows] at c2
  have c3 : num n i P ≤ #{f ∈ rows (n-8*m) | P (val n i m 0 0 f)} +
      #(rows n \ (rows (n-8*m)).image u) := by
    rw [← card_image_of_injective _ (more_inj (2*(2*m+0)) (2*(m+0)))]
    refine le_trans (card_le_card fun g hg => ?_) (card_union_le _ _)
    obtain ⟨h1,h2⟩ := mem_filter.mp hg
    by_cases c : g ∈ (rows (n-8*m)).image u
    · obtain ⟨f,hf,rfl⟩ := mem_image.mp c
      exact mem_union_left _ (mem_image.mpr ⟨f,mem_filter.mpr ⟨hf,h2⟩,rfl⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨h1,c⟩)
  omega

theorem compare {m : ℕ} (hm : 1 ≤ m) {R S C Q x W : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (h1 : R ≤ Real.exp x) (h2 : S ≤ Real.exp (C*x)) (h3 : (C+1)*x ≤ Q*m) (h4 : (2*Q+13)*m ≤ W) :
    (4^(3*m)*(R*S))^2*Real.exp (-W) < 1 := by
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have x1 : (4:ℝ)^(3*m) ≤ Real.exp (6*m) := by
    have : (4:ℝ) ≤ Real.exp 2 := by
      have := Real.quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 2 by norm_num); linarith
    calc (4:ℝ)^(3*m) ≤ Real.exp 2^(3*m) := pow_le_pow_left₀ (by norm_num) this _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have X : 4^(3*m)*(R*S) ≤ Real.exp ((6+Q)*m) := by
    calc _ ≤ Real.exp (6*m)*(Real.exp x*Real.exp (C*x)) := by gcongr
      _ = Real.exp (6*m+(C+1)*x) := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have Y : (4^(3*m)*(R*S))^2 ≤ Real.exp ((12+2*Q)*m) := by
    refine (pow_le_pow_left₀ (by positivity) X 2).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  refine lt_of_le_of_lt (mul_le_mul Y (Real.exp_le_exp.mpr (neg_le_neg h4)) (Real.exp_pos _).le
    (Real.exp_pos _).le) ?_
  rw [← Real.exp_add]
  exact Real.exp_lt_one_iff.mpr (by linarith)

theorem counts : ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ n ≥ N, ∃ i < n, 4*num n i (· ≠ 0) ≤ 3*p n ∧
    δ*p n ≤ num n i (0 < ·) ∧ δ*p n ≤ num n i (· < 0) := by
  obtain ⟨N₁,fam⟩ := family
  obtain ⟨C,nc,C0,_,cir⟩ := circle (ε:=1/100) (by norm_num)
  obtain ⟨A,nl,A0,_,lin⟩ := Line.line
  have al := alpha_pos
  set κ : ℝ := 1/(800*alpha) with hκ
  have κ0 : 0 < κ := by positivity
  set Q : ℝ := (C+1)/κ with hQ
  have Q0 : 0 < Q := by positivity
  set L : ℕ := ⌈2*Real.exp (2*Q+14)⌉₊ with hL
  have L1 : 2*Real.exp (2*Q+14) ≤ L := Nat.le_ceil _
  have L0 : (0:ℝ) < L := lt_of_lt_of_le (by positivity) L1
  have Llog : 2*Q+14 ≤ Real.log ((L+1)/2) := by
    rw [Real.le_log_iff_exp_le (by positivity)]; linarith
  set Λ : ℝ := A*Real.exp (16*alpha*L*κ) with hΛ
  have Λ0 : 0 < Λ := by positivity
  set δ : ℝ := 1/(500*L*Λ) with hδ
  have δ0 : 0 < δ := by positivity
  refine ⟨δ,δ0,?_⟩
  by_contra! no
  obtain ⟨N₂,no⟩ := no
  -- the numbers of added parts
  let m (n : ℕ) : ℕ := ⌈κ*√(n:ℝ)⌉₊
  have mdiv : Tendsto (fun n : ℕ => (m n:ℝ)/√(n:ℝ)) atTop (𝓝 κ) := by
    have h := (tendsto_nat_ceil_mul_div_atTop κ0.le).comp grow_sqrt
    exact h
  have j8 : Tendsto (fun n : ℕ => (((8*m n:ℕ)):ℝ)/√(n:ℝ)) atTop (𝓝 (8*κ)) := by
    refine (mdiv.const_mul 8).congr fun n => ?_
    push_cast; ring
  have rat := partition_ratio j8
  have e1 : alpha*(8*κ) = 1/100 := by rw [hκ]; field_simp; ring
  rw [e1] at rat
  have g1 : (98/100:ℝ) < Real.exp (-(1/100)) := by
    have := Real.add_one_le_exp (-(1/100:ℝ)); linarith
  have big1 := rat.eventually_const_lt g1
  have big2 := mdiv.eventually_lt_const (show κ < 2*κ by linarith)
  have big3 : ∀ᶠ n : ℕ in atTop, max (16*κ+1) (nc+1:ℝ) < √(n:ℝ) := grow_sqrt.eventually_gt_atTop _
  have big4 : ∀ᶠ n : ℕ in atTop, ((n+8*(L*m n)+1:ℕ):ℝ) ≤ Real.exp √(n:ℝ) := by
    have h := (Real.tendsto_exp_div_pow_atTop 2).comp grow_sqrt
    filter_upwards [h.eventually_ge_atTop (2+16*L*κ),big2,eventually_ge_atTop 1] with n a b c
    have n1 : (1:ℝ) ≤ n := by exact_mod_cast c
    have r1 : 1 ≤ √(n:ℝ) := Real.one_le_sqrt.mpr n1
    have rs : √(n:ℝ)^2 = n := Real.sq_sqrt (by linarith)
    simp only [Function.comp] at a
    rw [rs,le_div_iff₀ (by linarith)] at a
    rw [div_lt_iff₀ (by linarith)] at b
    have b' : (m n:ℝ) ≤ 2*κ*n := b.le.trans
      (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    have := mul_le_mul_of_nonneg_left b' (show 0 ≤ 8*(L:ℝ) by positivity)
    push_cast
    linarith
  obtain ⟨N₃,big⟩ := eventually_atTop.mp (big1.and (big2.and (big3.and big4)))
  obtain ⟨n,i,hn,hi,many,few⟩ := fam (N₁+N₂+N₃+nl+1) (by omega)
  obtain ⟨b1,b2,b3,b4⟩ := big n (by omega)
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have r1 : 1 ≤ √(n:ℝ) := Real.one_le_sqrt.mpr n1
  have r0 : 0 < √(n:ℝ) := by linarith
  have rs : √(n:ℝ)*√(n:ℝ) = n := Real.mul_self_sqrt (by linarith)
  have pn := positive_p n
  have mlow : κ*√(n:ℝ) ≤ m n := Nat.le_ceil _
  generalize m n = m at *
  rw [div_lt_iff₀ r0] at b2
  rw [lt_div_iff₀ pn] at b1
  have m1 : 1 ≤ m := by
    have : (0:ℝ) < m := lt_of_lt_of_le (by positivity) mlow
    exact_mod_cast this
  have m1' : (1:ℝ) ≤ m := by exact_mod_cast m1
  have b3a := (le_max_left _ _).trans_lt b3
  have b3b := (le_max_right _ _).trans_lt b3
  have big8 : 8*(m:ℝ)+nc < n := by
    have x : 8*(m:ℝ) ≤ 16*κ*√(n:ℝ) := by linarith
    have y : (16*κ+1)*√(n:ℝ) ≤ n := by
      calc _ ≤ √(n:ℝ)*√(n:ℝ) := mul_le_mul_of_nonneg_right b3a.le r0.le
        _ = n := rs
    linarith
  have big8' : 8*m+nc < n := by exact_mod_cast big8
  have m8 : 8*m < n := by omega
  -- the usual sign for each size
  let s (j : ℕ) : ℝ := if (num (n+2*j) (i+j) (· < 0):ℝ) < δ*p (n+2*j) then 1 else -1
  have hs (j : ℕ) : s j = 1 ∨ s j = -1 := by
    simp only [s]; split <;> simp
  have rare (j : ℕ) : (num (n+2*j) (i+j) (fun z => s j*(z:ℝ) < 0):ℝ) ≤ δ*p (n+2*j) := by
    by_cases h : (num (n+2*j) (i+j) (· < 0):ℝ) < δ*p (n+2*j)
    · have e : (fun z : ℤ => s j*(z:ℝ) < 0) = (· < 0) := by
        funext z; simp only [s,if_pos h,one_mul,Int.cast_lt_zero]
      rw [e]; exact h.le
    · have e : (fun z : ℤ => s j*(z:ℝ) < 0) = (0 < ·) := by
        funext z; simp only [s,if_neg h,neg_one_mul,neg_lt_zero,Int.cast_pos]
      rw [e]
      refine le_of_not_lt fun q => ?_
      exact h (no (n+2*j) (by omega) (i+j) (by omega) (few j) q.le)
  have rare' (a b : ℕ) (hab : a+2*b ≤ 4*(L*m)) :
      (#{f ∈ rows (n-8*m) | s (a+2*b)*(val n i m a b f:ℝ) < 0}:ℝ) ≤ δ*Λ*p n := by
    have h1 := pull (i:=i) m8.le a b (fun z => s (a+2*b)*(z:ℝ) < 0)
    have h1 : (#{f ∈ rows (n-8*m) | s (a+2*b)*(val n i m a b f:ℝ) < 0}:ℝ) ≤
        num (n+2*(a+2*b)) (i+(a+2*b)) (fun z => s (a+2*b)*(z:ℝ) < 0) := by exact_mod_cast h1
    have h2 := lin n (by omega) (n+2*(a+2*b))
    have h3 : Real.exp (alpha*(((n+2*(a+2*b):ℕ):ℝ)-n)/√(n:ℝ)) ≤ Real.exp (16*alpha*L*κ) := by
      refine Real.exp_le_exp.mpr ?_
      rw [div_le_iff₀ r0]
      have x : ((a+2*b:ℕ):ℝ) ≤ 4*(L*m) := by exact_mod_cast hab
      push_cast at x ⊢
      have y : (L:ℝ)*m ≤ L*(2*κ*√(n:ℝ)) := mul_le_mul_of_nonneg_left b2.le L0.le
      have := mul_le_mul_of_nonneg_left (show (a:ℝ)+2*b ≤ 8*L*κ*√(n:ℝ) by linarith) al.le
      linarith
    have h4 : (p (n+2*(a+2*b)):ℝ) ≤ Λ*p n := h2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 A0.le) pn.le)
    calc _ ≤ δ*p (n+2*(a+2*b)) := h1.trans (rare _)
      _ ≤ δ*(Λ*p n) := mul_le_mul_of_nonneg_left h4 δ0.le
      _ = _ := by ring
  -- indices at which a class has an unusual sign
  let badA (d q : ℕ) (f : ProfileFn) : Prop := s (4*d+q)*(val n i m (4*d+q) 0 f:ℝ) < 0
  let badB (d q : ℕ) (f : ProfileFn) : Prop := s (2*(2*d+q))*(val n i m 0 (2*d+q) f:ℝ) < 0
  let bad (d : ℕ) (f : ProfileFn) : Prop := (∃ q < 3, badA d q f) ∨ ∃ q < 2, badB d q f
  have badc (d : ℕ) (hd : d < L*m) : (#{f ∈ rows (n-8*m) | bad d f}:ℝ) ≤ 5*(δ*Λ*p n) := by
    have sub : (rows (n-8*m)).filter (bad d) ⊆
        ((range 3).biUnion fun q => (rows (n-8*m)).filter (badA d q)) ∪
          (range 2).biUnion fun q => (rows (n-8*m)).filter (badB d q) := by
      intro f hf
      obtain ⟨h1,h2⟩ := mem_filter.mp hf
      rcases h2 with ⟨q,hq,h⟩|⟨q,hq,h⟩
      · exact mem_union_left _ (mem_biUnion.mpr ⟨q,mem_range.mpr hq,mem_filter.mpr ⟨h1,h⟩⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨q,mem_range.mpr hq,mem_filter.mpr ⟨h1,h⟩⟩)
    have c1 : #((rows (n-8*m)).filter (bad d)) ≤
        ∑ q ∈ range 3, #((rows (n-8*m)).filter (badA d q)) +
          ∑ q ∈ range 2, #((rows (n-8*m)).filter (badB d q)) :=
      (card_le_card sub).trans ((card_union_le _ _).trans (add_le_add card_biUnion_le card_biUnion_le))
    have c2 : (#((rows (n-8*m)).filter (bad d)):ℝ) ≤
        ∑ q ∈ range 3, (#((rows (n-8*m)).filter (badA d q)):ℝ) +
          ∑ q ∈ range 2, (#((rows (n-8*m)).filter (badB d q)):ℝ) := by exact_mod_cast c1
    have c3 : ∀ q ∈ range 3, (#((rows (n-8*m)).filter (badA d q)):ℝ) ≤ δ*Λ*p n := by
      intro q hq
      have := mem_range.mp hq
      exact rare' (4*d+q) 0 (by omega)
    have c4 : ∀ q ∈ range 2, (#((rows (n-8*m)).filter (badB d q)):ℝ) ≤ δ*Λ*p n := by
      intro q hq
      have := mem_range.mp hq
      have h := rare' 0 (2*d+q) (by omega)
      rw [zero_add] at h
      exact h
    have c3 := sum_le_sum c3
    have c4 := sum_le_sum c4
    rw [sum_const,card_range,nsmul_eq_mul] at c3 c4
    push_cast at c3 c4
    linarith
  have total : ∑ f ∈ rows (n-8*m), (#{d ∈ range (L*m) | bad d f}:ℝ) ≤ m*(p n/100) := by
    simp_rw [card_filter]
    push_cast
    rw [sum_comm]
    have : ∀ d ∈ range (L*m), ∑ f ∈ rows (n-8*m), (if bad d f then (1:ℝ) else 0) ≤
        5*(δ*Λ*p n) := by
      intro d hd
      have := badc d (mem_range.mp hd)
      rw [card_filter] at this
      push_cast at this; exact this
    refine (sum_le_sum this).trans (le_of_eq ?_)
    rw [sum_const,card_range,nsmul_eq_mul,hδ]
    push_cast; field_simp; ring
  have mk := markov (fun f => (#{d ∈ range (L*m) | bad d f}:ℝ)) (fun _ _ => Nat.cast_nonneg _)
    (show (0:ℝ) < m by linarith) total
  rw [mul_div_cancel_left₀ _ (by linarith : (m:ℝ) ≠ 0)] at mk
  have ci := cir (n-8*m) (by omega)
  have pm : (p (n-8*m):ℝ) ≤ p n := by exact_mod_cast Moment.p_mono (Nat.sub_le n (8*m))
  have pb := push_back (i:=i) m8.le (· ≠ 0)
  have pb : (num n i (· ≠ 0):ℝ)+p (n-8*m) ≤ #{f ∈ rows (n-8*m) | val n i m 0 0 f ≠ 0}+p n := by
    exact_mod_cast pb
  have many : (p n:ℝ) < 5*num n i (· ≠ 0) := by exact_mod_cast many
  -- a class without exceptional behaviour
  obtain ⟨f,hf,hv,hc,hb⟩ : ∃ f ∈ rows (n-8*m), val n i m 0 0 f ≠ 0 ∧
      (∀ β : ℝ, ∏ q ∈ Icc 1 (n-8*m), unit (q*β)^f q ≤ Real.exp (C*√((n-8*m:ℕ):ℝ))) ∧
      (#{d ∈ range (L*m) | bad d f}:ℝ) ≤ m := by
    refine by_contradiction fun none => ?_
    push_neg at none
    have sub : (rows (n-8*m)).filter (fun f => val n i m 0 0 f ≠ 0) ⊆
        (rows (n-8*m)).filter (fun f => ¬ ∀ β : ℝ, ∏ q ∈ Icc 1 (n-8*m), unit (q*β)^f q ≤
          Real.exp (C*√((n-8*m:ℕ):ℝ))) ∪
        (rows (n-8*m)).filter fun f => (m:ℝ) < #{d ∈ range (L*m) | bad d f} := by
      intro f hf
      obtain ⟨h1,h2⟩ := mem_filter.mp hf
      by_cases h : ∀ β : ℝ, ∏ q ∈ Icc 1 (n-8*m), unit (q*β)^f q ≤ Real.exp (C*√((n-8*m:ℕ):ℝ))
      · exact mem_union_right _ (mem_filter.mpr ⟨h1,none f h1 h2 h⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨h1,h⟩)
    have c := (card_le_card sub).trans (card_union_le _ _)
    have c : (#{f ∈ rows (n-8*m) | val n i m 0 0 f ≠ 0}:ℝ) ≤ _ := Nat.cast_le.mpr c
    push_cast at c
    linarith
  have goodd (d : ℕ) (h : ¬ bad d f) : (∀ q < 3, ¬ badA d q f) ∧ ∀ q < 2, ¬ badB d q f := by
    simp only [bad,not_or,not_exists,not_and] at h; exact h
  have key := one_class (i:=i) m1 m8 (CycleWeights.mem.mp hf) hc hv hi
    ((range (L*m)).filter fun d => ¬ bad d f) (L*m) (fun d hd => mem_range.mp (mem_filter.mp hd).1)
    hs (fun d hd q hq => not_lt.mp ((goodd d (mem_filter.mp hd).2).1 q hq))
    (fun d hd q hq => not_lt.mp ((goodd d (mem_filter.mp hd).2).2 q hq))
  -- the final comparison
  have W : (2*Q+13)*(m:ℝ) ≤ ∑ d ∈ (range (L*m)).filter (fun d => ¬ bad d f),
      2*(m:ℝ)/(2*m+2*d+1) := by
    have h := weights (L:=L) m1
    have h' := mul_le_mul_of_nonneg_left Llog (show (0:ℝ) ≤ m by linarith)
    rw [← sum_filter_add_sum_filter_not (range (L*m)) (fun d => bad d f)] at h
    have b : ∑ d ∈ (range (L*m)).filter (fun d => bad d f), 2*(m:ℝ)/(2*m+2*d+1) ≤ m := by
      refine le_trans (sum_le_sum (g:=fun _ => (1:ℝ)) fun d _ => ?_) (by simpa using hb)
      have : (0:ℝ) ≤ d := Nat.cast_nonneg d
      rw [div_le_one (by linarith)]; linarith
    linarith
  have rm : √(n:ℝ) ≤ m/κ := by rw [le_div_iff₀ κ0]; linarith
  have x2 : √((n-8*m:ℕ):ℝ) ≤ √(n:ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le _ _)
  have x3 : (C+1)*√(n:ℝ) ≤ Q*m := by
    have := mul_le_mul_of_nonneg_left rm (show 0 ≤ C+1 by linarith)
    have e : (C+1)*(m/κ) = Q*m := by rw [hQ]; ring
    linarith
  exact absurd key (not_le.mpr (compare m1 (Nat.cast_nonneg _) (Real.exp_pos _).le b4
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left x2 C0.le)) x3 W))

/-! ### Irreducible representations -/

theorem class_share (n i : ℕ) (P : ℤ → Prop) :
    (Nat.card {C : Classes n // P (H n i (profile (representative C)))} : ℝ) /
      Nat.card (Classes n) = num n i P/p n := by
  have he := count_classes n (fun f => decide (P (H n i f)))
  simp only [decide_eq_true_eq] at he
  rw [he,← List.toFinset_card_of_nodup ((columns_nd n).filter _),Limit.total_eq]
  congr 2
  unfold num
  congr 1
  ext f
  simp [rows]

/-- **Limit points inside the triangle.** There is a `δ > 0` such that for infinitely many
`n` some irreducible complex representation of the symmetric group on `n` letters has only real
traces, the trace zero on at least a quarter of the conjugacy classes, a positive trace on at
least a share `δ` of them, and a negative trace on at least a share `δ`. -/
theorem inside : ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ n ≥ N,
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : Module.Finite ℂ V)
        (ρ : Representation ℂ (Perm (Fin n)) V),
      IsSimpleModule (MonoidAlgebra ℂ (Perm (Fin n))) ρ.asModule ∧
      (∀ g, (LinearMap.trace ℂ V (ρ g)).im = 0) ∧
      1/4 ≤ (Nat.card {C : ConjClasses (Perm (Fin n)) // ∀ g, ConjClasses.mk g = C →
          LinearMap.trace ℂ V (ρ g) = 0} : ℝ) / Nat.card (ConjClasses (Perm (Fin n))) ∧
      δ ≤ (Nat.card {C : ConjClasses (Perm (Fin n)) // ∀ g, ConjClasses.mk g = C →
          0 < (LinearMap.trace ℂ V (ρ g)).re} : ℝ) / Nat.card (ConjClasses (Perm (Fin n))) ∧
      δ ≤ (Nat.card {C : ConjClasses (Perm (Fin n)) // ∀ g, ConjClasses.mk g = C →
          (LinearMap.trace ℂ V (ρ g)).re < 0} : ℝ) / Nat.card (ConjClasses (Perm (Fin n))) := by
  obtain ⟨δ,d0,h⟩ := counts
  refine ⟨δ,d0,fun N => ?_⟩
  obtain ⟨n,hn,i,hi,c0,c1,c2⟩ := h N
  obtain ⟨V,ad,mo,fd,ρ,s,hs,si,tr⟩ := realise (r:=i) hi le_rfl
  have tr' (g : Perm (Fin n)) : LinearMap.trace ℂ V (ρ g) = ((s*H n i (profile g) : ℤ):ℂ) := tr g
  have pn := positive_p n
  have eq (R : ℂ → Prop) (P : ℤ → Prop) (h : ∀ z : ℤ, R ((s*z : ℤ):ℂ) ↔ P z) :
      (Nat.card {C : ConjClasses (Perm (Fin n)) // ∀ g, ConjClasses.mk g = C →
        R (LinearMap.trace ℂ V (ρ g))} : ℝ) / Nat.card (ConjClasses (Perm (Fin n))) =
        num n i P/p n := by
    rw [← class_share]
    have : (fun C : Classes n => ∀ g, ConjClasses.mk g = C → R (LinearMap.trace ℂ V (ρ g))) =
        fun C => P (H n i (profile (representative C))) := by
      funext C
      apply propext
      constructor
      · intro q
        have := q _ (mk_repr C)
        rw [tr'] at this
        exact (h _).mp this
      · intro q g hg
        subst hg
        rw [class_profile] at q
        rw [tr']; exact (h _).mpr q
    rw [this]
  refine ⟨n,hn,V,ad,mo,fd,ρ,si,fun g => by rw [tr',Complex.intCast_im],?_,?_,?_⟩
  · rw [eq (· = 0) (· = 0) (fun z => by
      simp only [Int.cast_eq_zero,mul_eq_zero]; exact or_iff_right hs),le_div_iff₀ pn]
    have c : num n i (· = 0)+num n i (· ≠ 0) = p n := by
      unfold num
      rw [← card_rows]
      convert filter_card_add_filter_neg_card_eq_card (s:=rows n) (fun f => H n i f = 0)
    have : p n ≤ 4*num n i (· = 0) := by omega
    have : (p n:ℝ) ≤ 4*num n i (· = 0) := by exact_mod_cast this
    linarith
  · rcases hs.lt_or_lt with q|q
    · rw [eq (fun z => 0 < z.re) (· < 0) (fun z => by
        show _ ↔ _; beta_reduce
        rw [Complex.intCast_re,Int.cast_pos]
        exact ⟨fun h => neg_of_mul_pos_right h q.le,fun h => mul_pos_of_neg_of_neg q h⟩),
        le_div_iff₀ pn]
      exact c2
    · rw [eq (fun z => 0 < z.re) (0 < ·) (fun z => by
        show _ ↔ _; beta_reduce
        rw [Complex.intCast_re,Int.cast_pos]; exact mul_pos_iff_of_pos_left q),le_div_iff₀ pn]
      exact c1
  · rcases hs.lt_or_lt with q|q
    · rw [eq (fun z => z.re < 0) (0 < ·) (fun z => by
        show _ ↔ _; beta_reduce
        rw [Complex.intCast_re,Int.cast_lt_zero]
        exact ⟨fun h => pos_of_mul_neg_right h q.le,fun h => mul_neg_of_neg_of_pos q h⟩),
        le_div_iff₀ pn]
      exact c1
    · rw [eq (fun z => z.re < 0) (· < 0) (fun z => by
        show _ ↔ _; beta_reduce
        rw [Complex.intCast_re,Int.cast_lt_zero]
        exact ⟨fun h => neg_of_mul_neg_right h q.le,fun h => mul_neg_of_pos_of_neg q h⟩),
        le_div_iff₀ pn]
      exact c2

end SignLaws.Interior
