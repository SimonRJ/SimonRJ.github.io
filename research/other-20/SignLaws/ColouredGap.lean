import SignLaws.Coloured
import ZTrace

/-!
# Coloured partitions without parts of given sizes

Almost every partition of `n` in `c` colours has a part whose size lies in a fixed long block
just above four times the square root of `n`.
-/
noncomputable section
open Filter Topology Real Finset
open scoped Classical
namespace SignLaws.Growth
open OPAC038 OPAC038.Limit OPAC038.Singletons OPAC038.CycleWeights Hopkins.Zeros
open PowerSeries (coeff mk X coeff_mk coeff_mul)

/-- The series of the partitions without parts of the sizes `a+1`, …, `a+m`. -/
def gap (a m : ℕ) : PowerSeries ℝ := mk fun n => ((avoidSet n a m).card:ℝ)

theorem gap_zero (a : ℕ) : gap a 0 = mk fun n => (p n:ℝ) := by
  unfold gap; simp only [omit_base]

theorem gap_succ (a m : ℕ) : gap a (m+1) = (1-X^(a+m+1)) * gap a m := by
  ext n
  rw [sub_mul,one_mul,map_sub,PowerSeries.coeff_X_pow_mul']
  unfold gap
  simp only [coeff_mk]
  split_ifs with h
  · rw [← omit_rec h]; push_cast; ring
  · rw [sub_zero]
    congr 2
    ext f
    rw [omit_mem,omit_mem]
    refine and_congr_right fun hf => ⟨fun g i hi => g i (by omega),fun g i hi => ?_⟩
    by_cases e : i = m
    · subst e; exact hf.2.1 _ (by omega)
    · exact g i (by omega)

variable {c : ℕ}

/-- The share that remains when one colour and one size are left out. -/
def keep (c : ℕ) := 1-exp (-(√c*alpha*4))

theorem keep_bounds (hc : 0 < c) : 0 < keep c ∧ keep c < 1 := by
  have h : 0 < √(c:ℝ)*alpha*4 :=
    mul_pos (mul_pos (Real.sqrt_pos.mpr (by exact_mod_cast hc)) alpha_pos) (by norm_num)
  unfold keep
  have := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h)
  have := exp_pos (-(√(c:ℝ)*alpha*4))
  constructor <;> linarith

/-- The shares of a family of series tend to the limits that belong to a constant `r`. -/
def Has (c : ℕ) (W : ℕ → PowerSeries ℝ) (r : ℝ) : Prop :=
  ∀ (d : ℕ → ℕ) (x : ℝ), Tendsto (fun n => (d n:ℝ)/√(n:ℝ)) atTop (𝓝 x) →
    Tendsto (fun n => coeff ℝ (n-d n) (W n) / coloured c n) atTop
      (𝓝 (exp (-(√c*alpha*x))*r))

theorem Has.step {W : ℕ → PowerSeries ℝ} {r : ℝ} (h : Has c W r) (m : ℕ) :
    Has c (fun n => (1-X^(cut n+m+1)) * W n) (r * keep c) := by
  intro d x hd
  have he : Tendsto (fun n => ((d n + (cut n+m+1):ℕ):ℝ)/√(n:ℝ)) atTop (𝓝 (x+4)) := by
    simpa [add_div] using hd.add (cut_lim m)
  have h' := (h d x hd).sub (h _ _ he)
  have e : exp (-(√c*alpha*x))*r - exp (-(√c*alpha*(x+4)))*r =
      exp (-(√c*alpha*x))*(r*keep c) := by
    rw [mul_add,neg_add,exp_add]; unfold keep; ring
  rw [e] at h'
  apply h'.congr'
  filter_upwards [(shift_growth he).2.1] with n hn
  rw [sub_mul,one_mul,map_sub,PowerSeries.coeff_X_pow_mul',if_pos (by omega),← sub_div,
    Nat.sub_sub]

theorem Has.steps {W : ℕ → PowerSeries ℝ} {r : ℝ} (h : Has c W r) (m k : ℕ) :
    Has c (fun n => (1-X^(cut n+m+1))^k * W n) (r * keep c^k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have := ih.step m
    simp only [← mul_assoc,← pow_succ'] at this
    rw [mul_assoc,← pow_succ] at this
    exact this

theorem has_gap (hc : 0 < c) (m : ℕ) : Has c (fun n => gap (cut n) m^c) ((keep c^c)^m) := by
  induction m with
  | zero =>
    intro d x hd
    have t := (coloured_law hc).ratio hd
    rw [pow_zero,mul_one]
    refine t.congr fun n => ?_
    beta_reduce
    rw [gap_zero]
    have e : (mk fun n => (p n:ℝ)) = PowerSeries.map (Nat.castRingHom ℝ) part := by
      ext; simp [part]
    rw [e,← map_pow,PowerSeries.coeff_map]
    rfl
  | succ m ih =>
    have t := ih.steps m c
    simp only [← mul_pow,← gap_succ] at t
    rw [pow_succ]
    exact t

theorem gap_share (hc : 0 < c) (m : ℕ) :
    Tendsto (fun n => coeff ℝ n (gap (cut n) m^c) / coloured c n) atTop
      (𝓝 ((keep c^c)^m)) := by
  simpa using has_gap hc m (fun _ => 0) 0 (by simp)

/-! ## The families of profiles -/

variable {C : Type} [Fintype C]

/-- The families of cycle counts in the colours `C`, without lengths `a+1`, …, `a+m`. -/
def families (C : Type) [Fintype C] (n a m : ℕ) : Finset (C → ProfileFn) :=
  (finsuppAntidiag univ n).biUnion fun l => Fintype.piFinset fun x => avoidSet (l x) a m

theorem profile_ext {n m : ℕ} {f : ProfileFn} (a : Profile n f) (b : Profile m f) : n = m := by
  have key : ∀ {n m : ℕ}, n ≤ m → Profile n f → weight m f = n := by
    intro n m h a
    induction m,h using Nat.le_induction with
    | base => exact a.2.2
    | succ m h ih =>
      unfold weight at ih ⊢
      rw [total,ih,a.2.1 _ (by omega),mul_zero,add_zero]
  rcases le_total n m with h|h
  · rw [← key h a,b.2.2]
  · rw [← key h b,a.2.2]

theorem families_card (n a m : ℕ) :
    ((families C n a m).card:ℝ) = coeff ℝ n (gap a m^Fintype.card C) := by
  unfold families
  rw [card_biUnion]
  · rw [← card_univ,← prod_const,PowerSeries.coeff_prod]
    push_cast
    refine sum_congr rfl fun l _ => ?_
    rw [Fintype.card_piFinset]
    push_cast
    exact prod_congr rfl fun x _ => by rw [gap,coeff_mk]
  · intro l _ l' _ hne
    rw [Function.onFun,disjoint_left]
    intro F hF hF'
    apply hne
    ext x
    exact profile_ext (omit_mem.mp (Fintype.mem_piFinset.mp hF x)).1
      (omit_mem.mp (Fintype.mem_piFinset.mp hF' x)).1

theorem weight_sum (n : ℕ) (F : C → ProfileFn) :
    weight n (fun k => ∑ x, F x k) = ∑ x, weight n (F x) := by
  unfold weight
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total]; rw [ih,sum_add_distrib,mul_sum]

theorem weight_self (N : ℕ) (f : ProfileFn) (z : f 0 = 0) (h : ∀ i, N < i → f i = 0) :
    Profile (weight N f) f := by
  have big (i : ℕ) (hi : f i ≠ 0) : i ≤ weight N f := by
    have iN : i ≤ N := by by_contra! c; exact hi (h i c)
    have mono : ∀ {a b}, a ≤ b → weight a f ≤ weight b f := by
      intro a b hab
      induction b,hab using Nat.le_induction with
      | base => exact le_rfl
      | succ b _ ih => exact ih.trans (Nat.le_add_right _ _)
    refine le_trans ?_ (mono iN)
    cases i with
    | zero => exact Nat.zero_le _
    | succ i =>
      unfold weight; rw [total]
      exact (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hi)).trans (Nat.le_add_left _ _)
  refine ⟨z,fun i hi => by by_contra c; exact absurd (big i c) (by omega),?_⟩
  have ext : ∀ {a b}, a ≤ b → (∀ i, a < i → f i = 0) → weight b f = weight a f := by
    intro a b hab v
    induction b,hab using Nat.le_induction with
    | base => rfl
    | succ b q ih => unfold weight at ih ⊢; rw [total,ih,v _ (by omega),mul_zero,add_zero]
  have v : ∀ i, weight N f < i → f i = 0 :=
    fun i hi => by by_contra c; exact absurd (big i c) (by omega)
  rcases le_total (weight N f) N with q|q
  · exact (ext q v).symm
  · exact ext q h

theorem mem_families {n a m : ℕ} {F : C → ProfileFn} :
    F ∈ families C n a m ↔ Profile n (fun k => ∑ x, F x k) ∧ ∀ x, avoids a m (F x) := by
  unfold families
  simp only [mem_biUnion,mem_finsuppAntidiag,Fintype.mem_piFinset,omit_mem]
  constructor
  · rintro ⟨l,⟨hl,-⟩,h⟩
    refine ⟨?_,fun x => (h x).2⟩
    have le (x : C) : l x ≤ n := by
      rw [← hl]; exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ x)
    have v (x : C) (i : ℕ) (hi : n < i) : F x i = 0 := (h x).1.2.1 i ((le x).trans_lt hi)
    refine ⟨sum_eq_zero fun x _ => (h x).1.1,fun i hi => sum_eq_zero fun x _ => v x i hi,?_⟩
    rw [weight_sum,← hl]
    exact sum_congr rfl fun x _ => profile_ext
      (weight_self _ _ (h x).1.1 (by rw [hl]; exact v x)) (h x).1
  · rintro ⟨h,av⟩
    have z (x : C) : F x 0 = 0 := sum_eq_zero_iff.mp h.1 x (mem_univ x)
    have v (x : C) (i : ℕ) (hi : n < i) : F x i = 0 := sum_eq_zero_iff.mp (h.2.1 i hi) x (mem_univ x)
    refine ⟨Finsupp.equivFunOnFinite.symm fun x => weight n (F x),⟨?_,subset_univ _⟩,
      fun x => ⟨weight_self n _ (z x) (v x),av x⟩⟩
    have := h.2.2
    rw [weight_sum] at this
    exact this

theorem families_zero (n : ℕ) : ((families C n 0 0).card:ℝ) = coloured (Fintype.card C) n := by
  rw [families_card,gap_zero]
  have e : (mk fun n => (p n:ℝ)) = PowerSeries.map (Nat.castRingHom ℝ) part := by
    ext; simp [part]
  rw [e,← map_pow,PowerSeries.coeff_map]
  rfl

/-- Few families have no cycle whose length lies in a long block above the cut. -/
theorem few_families (C : Type) [Fintype C] [Nonempty C] {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, ∀ᶠ n in atTop,
      ((families C n (cut n) m).card:ℝ) ≤ ε * (families C n 0 0).card := by
  have hc : 0 < Fintype.card C := Fintype.card_pos
  have b := keep_bounds hc
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one he
    (pow_lt_one₀ b.1.le b.2 hc.ne' : keep (Fintype.card C)^Fintype.card C < 1)
  refine ⟨m,?_⟩
  filter_upwards [(gap_share hc m).eventually (gt_mem_nhds hm)] with n hn
  have q : 0 < (coloured (Fintype.card C) n:ℝ) := (coloured_law hc).pp n
  rw [families_card,families_zero]
  exact ((div_lt_iff₀ q).mp hn).le

end SignLaws.Growth
