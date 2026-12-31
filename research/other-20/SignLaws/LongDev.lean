import SignLaws.LongLaw

/-!
# The logarithmic sums of the beads

For most partitions of `n` the sums of `log |z - y|` over the beads `y` differ from the
means by at most `n^(3/8)`, for all places `z` below `2n` at once.
-/
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace SignLaws.Long
open OPAC038 OPAC038.Singletons OPAC038.Tilt OPAC038.Tilt.ExactDegree

variable {n L : ℕ}

theorem tail_sum (hL : 0 < L) (n : ℕ) :
    ∑ j ∈ range n, exp (-(((j:ℝ)+1/2)/L)) ≤ L := by
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  have step (j : ℕ) : exp (-(((j:ℝ)+1/2)/L)) ≤ L*(exp (-((j:ℝ)/L)) - exp (-(((j+1:ℕ):ℝ)/L))) := by
    have h0 : 0 ≤ 1/(2*(L:ℝ)) := by positivity
    have s := Real.self_le_sinh_iff.mpr h0
    rw [Real.sinh_eq] at s
    have a : exp (-((j:ℝ)/L)) = exp (-(((j:ℝ)+1/2)/L)) * exp (1/(2*(L:ℝ))) := by
      rw [← exp_add]; congr 1; field_simp; ring
    have b : exp (-(((j+1:ℕ):ℝ)/L)) = exp (-(((j:ℝ)+1/2)/L)) * exp (-(1/(2*(L:ℝ)))) := by
      rw [← exp_add]; congr 1; push_cast; field_simp; ring
    rw [a,b,← mul_sub,mul_left_comm]
    apply le_mul_of_one_le_right (exp_pos _).le
    have : (1:ℝ) = L*(2*(1/(2*(L:ℝ)))) := by field_simp; ring
    calc (1:ℝ) = L*(2*(1/(2*(L:ℝ)))) := this
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hl.le
  refine (sum_le_sum fun j _ => step j).trans ?_
  rw [← mul_sum,sum_range_sub' (fun j : ℕ => exp (-((j:ℝ)/L)))]
  have : exp (-(((0:ℕ):ℝ)/L)) = 1 := by simp
  rw [this]
  have := exp_pos (-((n:ℝ)/L))
  nlinarith

theorem variance_le (hL : 0 < L) (n : ℕ) :
    ∑ i ∈ range (2*n), occ n L i*(1-occ n L i) ≤ 2*L := by
  rw [two_mul n,sum_range_add]
  have a : ∑ i ∈ range n, occ n L (n+i)*(1-occ n L (n+i)) ≤ L := by
    refine le_trans (sum_le_sum fun j _ => ?_) (tail_sum hL n)
    have e : site n (n+j) = (j:ℝ)+1/2 := by unfold site; push_cast; ring
    have h := occ_ratio n L (n+j)
    rw [e] at h
    have x := occ_pos n L (n+j)
    have y := occ_lt n L (n+j)
    have z := exp_pos (-(((j:ℝ)+1/2)/L))
    have : occ n L (n+j) ≤ exp (-(((j:ℝ)+1/2)/L)) := by nlinarith
    nlinarith
  have b : ∑ i ∈ range n, occ n L i*(1-occ n L i) ≤ L := by
    rw [← sum_range_reflect]
    refine le_trans (sum_le_sum fun j hj => ?_) (tail_sum hL n)
    have hj := mem_range.mp hj
    have e : site n (n-1-j) = -((j:ℝ)+1/2) := by
      unfold site
      rw [show n-1-j = n-(j+1) by omega,Nat.cast_sub (by omega)]; push_cast; ring
    have x := occ_pos n L (n-1-j)
    have y := occ_lt n L (n-1-j)
    have : 1-occ n L (n-1-j) = exp (-(((j:ℝ)+1/2)/L)) * occ n L (n-1-j) := by
      unfold occ
      rw [e,neg_div]
      have := exp_pos (-(((j:ℝ)+1/2)/L))
      field_simp
    rw [this]
    have z := exp_pos (-(((j:ℝ)+1/2)/L))
    have : occ n L (n-1-j)*occ n L (n-1-j) ≤ 1 := by nlinarith
    calc _ = exp (-(((j:ℝ)+1/2)/L)) * (occ n L (n-1-j)*occ n L (n-1-j)) := by ring
      _ ≤ _ := mul_le_of_le_one_right z.le this
  linarith

theorem one_side (hL : 0 < L) (a : ℕ → ℝ) (ha : ∀ i, |a i| ≤ 1) {θ t : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    ∑ B ∈ (range (2*n)).powerset.filter (fun B => t < dev n L a B), ind n L B ≤
      exp (θ^2*(2*L) - θ*t) := by
  have m := dev_mgf n L a ha θ (by rwa [abs_of_nonneg h0])
  have v := mul_le_mul_of_nonneg_left (variance_le hL n) (sq_nonneg θ)
  have m := m.trans (exp_le_exp.mpr v)
  have q : (∑ B ∈ (range (2*n)).powerset.filter (fun B => t < dev n L a B), ind n L B) * exp (θ*t) ≤
      exp (θ^2*(2*L)) := by
    refine le_trans ?_ m
    rw [sum_mul]
    refine (sum_le_sum fun B hB => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun B _ _ => mul_nonneg (ind_nonneg _ _ _) (exp_pos _).le)
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (ind_nonneg _ _ _)
    exact mul_le_mul_of_nonneg_left (mem_filter.mp hB).2.le h0
  rwa [exp_sub,le_div_iff₀ (exp_pos _)]

theorem two_sides (hL : 0 < L) (a : ℕ → ℝ) (ha : ∀ i, |a i| ≤ 1) {θ t : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    ∑ B ∈ (range (2*n)).powerset.filter (fun B => t < |dev n L a B|), ind n L B ≤
      2*exp (θ^2*(2*L) - θ*t) := by
  have x := one_side (n:=n) hL a ha (t:=t) h0 h1
  have y := one_side (n:=n) hL (fun i => -a i) (fun i => by rw [abs_neg]; exact ha i) (t:=t) h0 h1
  have : (range (2*n)).powerset.filter (fun B => t < |dev n L a B|) ⊆
      (range (2*n)).powerset.filter (fun B => t < dev n L a B) ∪
      (range (2*n)).powerset.filter (fun B => t < dev n L (fun i => -a i) B) := by
    intro B hB
    obtain ⟨u,v⟩ := mem_filter.mp hB
    rw [mem_union,mem_filter,mem_filter,dev_neg]
    rcases lt_abs.mp v with h|h
    · exact Or.inl ⟨u,h⟩
    · exact Or.inr ⟨u,h⟩
  have z := (sum_le_sum_of_subset_of_nonneg this fun B _ _ => ind_nonneg n L B).trans
    (sum_union_inter (s₁:=(range (2*n)).powerset.filter (fun B => t < dev n L a B))
      (s₂:=(range (2*n)).powerset.filter (fun B => t < dev n L (fun i => -a i) B))
      (f:=ind n L) ▸ le_add_of_nonneg_right (sum_nonneg fun B _ => ind_nonneg n L B))
  linarith

theorem union_bound {ι α : Type} [DecidableEq α] (s : Finset ι) (t : ι → Finset α) (f : α → ℝ)
    (h : ∀ x, 0 ≤ f x) : ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [biUnion_insert,sum_insert hi]
    have := sum_union_inter (s₁:=t i) (s₂:=s.biUnion t) (f:=f)
    have : 0 ≤ ∑ x ∈ t i ∩ s.biUnion t, f x := sum_nonneg fun x _ => h x
    linarith

/-- The logarithmic coefficients. -/
def lg (z y : ℕ) : ℝ := log ((z:ℝ)-y)

theorem lg_abs {n z y : ℕ} (hn : 0 < n) (hz : z < 2*n) (hy : y < 2*n) : |lg z y| ≤ log (2*n) := by
  unfold lg
  have big : 0 ≤ log (2*(n:ℝ)) := log_nonneg (by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  rcases eq_or_ne z y with rfl|ne
  · simpa using big
  rw [← log_abs]
  have a : (1:ℝ) ≤ |(z:ℝ)-y| := by
    have : (z:ℤ)-y ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ne)
    have := Int.one_le_abs this
    exact_mod_cast this
  have b : |(z:ℝ)-y| ≤ 2*n := by
    have : |(z:ℤ)-y| ≤ 2*n := by rw [abs_le]; constructor <;> omega
    exact_mod_cast this
  rw [abs_of_nonneg (log_nonneg a)]
  exact log_le_log (by linarith) b

/-- The bead sets with an unusual logarithmic sum. -/
def wild (n : ℕ) (B : Finset ℕ) : Prop :=
  ∃ z < 2*n, (n:ℝ)^(3/8:ℝ) < |dev n (lengthScale n) (lg z) B|

theorem wild_ind : ∀ᶠ n : ℕ in atTop,
    ∑ B ∈ (range (2*n)).powerset.filter (wild n), ind n (lengthScale n) B ≤
      (2*n)*(2*exp (32 - (n:ℝ)^(3/32:ℝ))) := by
  have l := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/32 by norm_num)).bound
    (show (0:ℝ) < 1/2 by norm_num)
  have l' := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually l
  have l2 := (tendsto_rpow_atTop (show (0:ℝ) < 1/32 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ)) |>.eventually_ge_atTop 2
  filter_upwards [l',l2,eventually_gt_atTop 0] with n h1 h2 hn
  have hL := length_positive hn
  set L := lengthScale n
  have np : (1:ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0:ℝ) < n := by linarith
  set M := (n:ℝ)^(1/32:ℝ)
  have M0 : 0 < M := rpow_pos_of_pos n0 _
  have small : log (2*n) ≤ M := by
    rw [log_mul (by norm_num) n0.ne']
    have a : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
    rw [Real.norm_of_nonneg (log_nonneg np),Real.norm_of_nonneg M0.le] at h1
    have : (2:ℝ) ≤ M := h2
    linarith
  have sub : (range (2*n)).powerset.filter (wild n) ⊆ (range (2*n)).biUnion fun z =>
      (range (2*n)).powerset.filter fun B =>
        (n:ℝ)^(3/8:ℝ)/M < |dev n L (fun y => if y < 2*n then lg z y/M else 0) B| := by
    intro B hB
    obtain ⟨u,z,hz,w⟩ := mem_filter.mp hB
    refine mem_biUnion.mpr ⟨z,mem_range.mpr hz,mem_filter.mpr ⟨u,?_⟩⟩
    have : dev n L (fun y => if y < 2*n then lg z y/M else 0) B = dev n L (lg z) B/M := by
      unfold dev
      rw [sub_div,sum_div,sum_div]
      congr 1
      · exact sum_congr rfl fun i hi => if_pos (mem_range.mp (mem_powerset.mp u hi))
      · refine sum_congr rfl fun i hi => ?_
        beta_reduce
        rw [if_pos (mem_range.mp hi)]; ring
    rw [this,abs_div,abs_of_pos M0]
    exact div_lt_div_of_pos_right w M0
  refine (sum_le_sum_of_subset_of_nonneg sub fun B _ _ => ind_nonneg n L B).trans ?_
  refine (union_bound _ _ _ (ind_nonneg n L)).trans ?_
  refine (sum_le_card_nsmul _ _ (2*exp (32 - (n:ℝ)^(3/32:ℝ))) fun z hz => ?_).trans
    (by rw [card_range,nsmul_eq_mul]; push_cast; exact le_rfl)
  have hz := mem_range.mp hz
  set θ := (n:ℝ)^(-(1/4):ℝ)
  have t := two_sides (n:=n) hL (fun y => if y < 2*n then lg z y/M else 0) (fun y => by
    dsimp only
    split_ifs with hy
    · rw [abs_div,abs_of_pos M0,div_le_one M0]
      exact (lg_abs hn hz hy).trans small
    · simp) (θ:=θ) (t:=(n:ℝ)^(3/8:ℝ)/M) (rpow_nonneg n0.le _)
      (rpow_le_one_of_one_le_of_nonpos np (by norm_num))
  refine t.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num))
  have e1 : θ*((n:ℝ)^(3/8:ℝ)/M) = (n:ℝ)^(3/32:ℝ) := by
    unfold θ M
    rw [← rpow_sub n0,← rpow_add n0]; norm_num
  have e2 : θ^2 * √n = 1 := by
    unfold θ
    rw [← rpow_natCast,← rpow_mul n0.le,sqrt_eq_rpow,← rpow_add n0]; norm_num
  have l4 : (L:ℝ) ≤ 4*√n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt n0.le]
    have : (L:ℝ)^2 ≤ 16*n := by exact_mod_cast length_sq n
    linarith
  rw [e1]
  have := mul_le_mul_of_nonneg_left l4 (sq_nonneg θ)
  nlinarith

/-- For most partitions no logarithmic sum is unusual. -/
theorem wild_rare {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    (((beads n n).filter (wild n)).card : ℝ) ≤ ε * p n := by
  obtain ⟨C,hC,h⟩ := compare
  have lim : Tendsto (fun n : ℕ => C*4*exp 32*(2:ℝ)^4097*((n:ℝ)^(4098:ℝ)*exp (-(n:ℝ)^(3/32:ℝ))))
      atTop (𝓝 0) := by
    have a := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (4098*(32/3)) 1 one_pos).comp
      ((tendsto_rpow_atTop (show (0:ℝ) < 3/32 by norm_num)).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ)))
    have b := a.const_mul (C*4*exp 32*(2:ℝ)^4097)
    rw [mul_zero] at b
    refine b.congr fun n => ?_
    simp only [Function.comp]
    rw [← rpow_mul (Nat.cast_nonneg n)]
    norm_num
  filter_upwards [wild_ind,lim.eventually (gt_mem_nhds hε),eventually_gt_atTop 0] with n a b hn
  have np : (1:ℝ) ≤ n := by exact_mod_cast hn
  have pp : (0:ℝ) ≤ p n := Nat.cast_nonneg _
  refine (h n hn (wild n)).trans ?_
  have c : ((n:ℝ)+1)^4097 ≤ (2:ℝ)^4097*(n:ℝ)^4097 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have e : (n:ℝ)^(4098:ℝ) = (n:ℝ)^4097*n := by
    rw [show (4098:ℝ) = ((4098:ℕ):ℝ) by norm_num,rpow_natCast,pow_succ]
  have x : exp (32 - (n:ℝ)^(3/32:ℝ)) = exp 32*exp (-(n:ℝ)^(3/32:ℝ)) := by
    rw [← exp_add]; ring_nf
  calc _ ≤ C*((2:ℝ)^4097*(n:ℝ)^4097)*p n*((2*n)*(2*exp (32 - (n:ℝ)^(3/32:ℝ))))   := by
        have := sum_nonneg fun B (_ : B ∈ (range (2*n)).powerset.filter (wild n)) =>
          ind_nonneg n (lengthScale n) B
        gcongr
    _ = (C*4*exp 32*(2:ℝ)^4097*((n:ℝ)^(4098:ℝ)*exp (-(n:ℝ)^(3/32:ℝ))))*p n := by
      rw [e,x]
      generalize (2:ℝ)^4097 = A
      generalize (n:ℝ)^4097 = D
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right b.le pp

end SignLaws.Long
