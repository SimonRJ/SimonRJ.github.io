import SignLaws.LongCount

/-!
# Columns with one long cycle of odd length

If `k` is odd and `k π/√(6n)` tends to `κ`, then the irreducible characters of the symmetric group
on `n` letters are positive on a cycle of length `k` for the share `(1 + e^(-κ))/2` in the limit,
negative for the share `(1 - e^(-κ))/2`, and zero for the share `0`.
-/
noncomputable section
open Finset Real Filter Topology Equiv
open scoped Classical
namespace SignLaws.Long
open OPAC038 OPAC038.Singletons OPAC038.Tilt.ExactDegree

theorem site_bound {n k E : ℕ} {T' T : ℝ} (f : Fit n k E T' T) (sp : 0 < sc n) {i : ℕ}
    (hi' : i ∈ win n T') : qd (rate n) (dst n i) ≤ exp T*rate n ∧
      qd (rate n) (dst n i - k) ≤ exp T*rate n ∧ 0 < qd (rate n) (dst n i) ∧
      0 < qd (rate n) (dst n i - k) := by
  refine ⟨?_,?_,qd_pos _ _,qd_pos _ _⟩
  · rw [← q_dst]; exact (q_win sp (win_mono f.sub hi')).1
  · rw [← (mate_dst f hi').1,← q_dst]
    exact (q_win sp (mem_sdiff.mp (mate_win f hi')).1).1

/-- The sums over the leading places are asymptotic to the main sums. -/
theorem sum_near (T' T : ℝ) (hT : T' ≤ T) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    ∀ c : ℕ → ℕ → ℝ, (∀ i j, 0 ≤ c i j ∧ c i j ≤ 2) →
      |∑ i ∈ win n T', wsum n T {i} (fun j => -c i j) -
        (∑ i ∈ win n T', q n i*∏ j ∈ win n T \ {i}, (1+(-c i j)*q n j))*p n| ≤ ε*p n := by
  have e0 : 0 < ε/(4*exp T') := by positivity
  filter_upwards [independent T 1 e0,far_sum] with n h fs c hc
  have pp : (0:ℝ) ≤ p n := Nat.cast_nonneg _
  rw [sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have each (i : ℕ) (hi' : i ∈ win n T') : |wsum n T {i} (fun j => -c i j) -
      q n i*(∏ j ∈ win n T \ {i}, (1+(-c i j)*q n j))*p n| ≤ ε/(4*exp T')*(q n i*p n) := by
    have := h {i} (singleton_subset_iff.mpr (win_mono hT hi')) (by simp) (fun j => -c i j)
      (fun j => by rw [abs_neg,abs_of_nonneg (hc i j).1]; exact (hc i j).2)
    rwa [prod_singleton] at this
  refine (sum_le_sum each).trans ?_
  rw [← mul_sum,← sum_mul]
  have : ∑ i ∈ win n T', q n i ≤ 4*exp T' := by
    refine (sum_le_sum_of_subset_of_nonneg (fun i hi' => ?_) fun i _ _ => (q_pos n i).le).trans (fs T')
    obtain ⟨a,b,-⟩ := mem_filter.mp hi'
    exact mem_filter.mpr ⟨a,b⟩
  calc _ ≤ ε/(4*exp T')*(4*exp T'*p n) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right this pp) e0.le
    _ = _ := by field_simp; ring

theorem exponent_one {κ ρ T' : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) {k : ℕ → ℕ}
    (hk : Tendsto (fun n => rate n*k n) atTop (𝓝 κ)) :
    ∃ η : ℝ, 0 < η ∧ 8*η ≤ κ ∧ ∀ᶠ n : ℕ in atTop, ∀ i ∈ win n T',
      |∑ j ∈ win n (T'+κ+3) \ {i}, c1 n (k n) (gapE n η) i j*q n j -
        2*Y (rate n) (dst n i)| ≤ ρ := by
  have lim : Tendsto (fun η : ℝ => 4*exp T'*(exp (2*η)-1)) (𝓝 0) (𝓝 0) := by
    have : Continuous fun η : ℝ => 4*exp T'*(exp (2*η)-1) := by fun_prop
    simpa using this.tendsto 0
  obtain ⟨δ,δ0,hδ⟩ := Metric.eventually_nhds_iff.mp (lim.eventually_le_const
    (show 0 < ρ/4 by positivity))
  set η := min (δ/2) (κ/8)
  have η0 : 0 < η := lt_min (by positivity) (by positivity)
  have ηδ : 4*exp T'*(exp (2*η)-1) ≤ ρ/4 := hδ (by
    rw [Real.dist_eq,sub_zero,abs_of_pos η0]
    have := min_le_left (δ/2) (κ/8); linarith)
  have ηκ : 8*η ≤ κ := by have := min_le_right (δ/2) (κ/8); linarith
  refine ⟨η,η0,ηκ,?_⟩
  have s1 : Tendsto (fun n => exp (T'+κ+3)*rate n) atTop (𝓝 0) := by
    simpa using rate_zero.const_mul (exp (T'+κ+3))
  filter_upwards [fit η0 ηκ hk (T':=T'),gapE_bounds η0,Y_lo T',Y_hi (show 0 < ρ/8 by positivity),
    s1.eventually_le_const (show 0 < ρ/8 by positivity),sc_top.eventually_gt_atTop 0]
    with n f h1 h2 h3 h4 sp i hi'
  have r := rate_pos f.npos
  obtain ⟨q1,q2,q3,q4⟩ := site_bound f sp hi'
  have y1 := (Y_anti r ((mem_win f.npos).mp hi').2.1).trans h2.2
  have y0 := Y_pos r (dst n i)
  have y3 := Y_pos r (hi n)
  rw [weight_one f hi',Y_shift]
  have E1 : (1:ℝ) ≤ gapE n η := by exact_mod_cast f.Epos
  push_cast
  have x1 : 1 ≤ exp (rate n*((gapE n η:ℝ)-1)) :=
    one_le_exp (mul_nonneg r.le (by linarith))
  have x2 : exp (rate n*((gapE n η:ℝ)-1)) ≤ exp (2*η) := exp_le_exp.mpr (by nlinarith [h1.2])
  set X := exp (rate n*((gapE n η:ℝ)-1))
  set Z := Y (rate n) (dst n i)
  have z1 : 0 ≤ 2*Z*(X-1) := by have := sub_nonneg.mpr x1; positivity
  have z2 : 2*Z*(X-1) ≤ 4*exp T'*(exp (2*η)-1) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
  rw [abs_le]
  constructor <;> nlinarith

theorem exponent_two {κ ρ T' η : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (η0 : 0 < η) (ηκ : 8*η ≤ κ)
    {k : ℕ → ℕ} (hk : Tendsto (fun n => rate n*k n) atTop (𝓝 κ)) :
    ∀ᶠ n : ℕ in atTop, ∀ i ∈ win n T',
      |∑ j ∈ win n (T'+κ+3) \ {i}, c2 n (k n) (gapE n η) i j*q n j -
        2*exp κ*Y (rate n) (dst n i)| ≤ ρ := by
  have s1 : Tendsto (fun n => exp (T'+κ+3)*rate n) atTop (𝓝 0) := by
    simpa using rate_zero.const_mul (exp (T'+κ+3))
  have s2 : Tendsto (fun n => 4*exp T'*|exp (rate n*((k n:ℝ)-1)) - exp κ|) atTop (𝓝 0) := by
    have a : Tendsto (fun n => rate n*((k n:ℝ)-1)) atTop (𝓝 κ) := by
      have := hk.sub rate_zero
      rw [sub_zero] at this
      exact this.congr fun n => by ring
    have b := ((Real.continuous_exp.tendsto κ).comp a).sub_const (exp κ)
    rw [sub_self] at b
    simpa using b.abs.const_mul (4*exp T')
  filter_upwards [fit η0 ηκ hk (T':=T'),Y_lo T',Y_hi (show 0 < ρ/8 by positivity),
    s1.eventually_le_const (show 0 < ρ/8 by positivity),
    s2.eventually_le_const (show 0 < ρ/4 by positivity),sc_top.eventually_gt_atTop 0]
    with n f h2 h3 h4 h5 sp i hi'
  have r := rate_pos f.npos
  obtain ⟨q1,q2,q3,q4⟩ := site_bound f sp hi'
  have y1 := (Y_anti r ((mem_win f.npos).mp hi').2.1).trans h2.2
  have y0 := Y_pos r (dst n i)
  have y3 := Y_pos r (hi n)
  rw [weight_two f hi',Y_shift]
  push_cast
  set X := exp (rate n*((k n:ℝ)-1))
  set Z := Y (rate n) (dst n i)
  have z : |2*Z*(X-exp κ)| ≤ ρ/4 := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*Z)]
    exact (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)).trans h5
  have z := abs_le.mp z
  rw [abs_le]
  constructor <;> nlinarith [z.1,z.2]

/-- The sign law on bead sets. -/
theorem bead_law {κ : ℝ} (hκ : 0 < κ) {k : ℕ → ℕ} (hodd : ∀ n, Odd (k n))
    (hk : Tendsto (fun n => rate n*k n) atTop (𝓝 κ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (((beads n n).filter fun B => total (k n) B = 0).card : ℝ) ≤ ε*p n ∧
      |(((beads n n).filter fun B => 0 < total (k n) B).card : ℝ) - (1+exp (-κ))/2*p n| ≤ ε*p n ∧
      |(((beads n n).filter fun B => total (k n) B < 0).card : ℝ) - (1-exp (-κ))/2*p n| ≤
        ε*p n := by
  set ε' := ε/10
  have ε0 : 0 < ε' := by positivity
  obtain ⟨ρ1,ρ10,T1,H1⟩ := leader_sum (a:=2) (ε:=ε'/2) two_pos (by positivity)
  obtain ⟨ρ2,ρ20,T2,H2⟩ := leader_sum (a:=2*exp κ) (ε:=ε'/2) (by positivity) (by positivity)
  set T' := max T1 T2
  have hT : T' ≤ T'+κ+3 := by linarith
  obtain ⟨η,η0,ηκ,e1⟩ := exponent_one (T':=T') hκ ρ10 hk
  have e2 := exponent_two (T':=T') hκ ρ20 η0 ηκ hk
  obtain ⟨c,hc,dom⟩ := lead_main
  filter_upwards [H1 T' (le_max_left _ _) _ hT,H2 T' (le_max_right _ _) _ hT,e1,e2,
    sum_near T' (T'+κ+3) hT (show 0 < ε'/2 by positivity),wild_rare ε0,outer_rare ε0,
    fit η0 ηκ hk (T':=T'),dom,far_enough (T':=T') η0 hκ hk,big_gap η0 hκ hc hk]
    with n h1 h2 e1 e2 near w o f dom fe bg
  have pp : (0:ℝ) ≤ p n := Nat.cast_nonneg _
  have D : Dominates n (k n) (gapE n η) T' := by
    intro B hB hw i hi' ld
    obtain ⟨-,a,b⟩ := (mem_win f.npos).mp hi'
    have := f.room
    have := f.low
    have := f.kpos
    exact dom B hB hw _ _ i f.kpos f.Epos ld (fe.trans a) (bg _ (by omega) b)
  have r1 := h1 _ (c1_range n (k n) (gapE n η)) e1
  have r2 := h2 _ (c2_range n (k n) (gapE n η)) e2
  have n1 := near _ (c1_range n (k n) (gapE n η))
  have n2 := near _ (c2_range n (k n) (gapE n η))
  have v : 2/(2*exp κ) = exp (-κ) := by rw [exp_neg]; field_simp
  rw [div_self two_ne_zero] at r1
  rw [v] at r2
  have comb {x y v : ℝ} (a : |y-v| ≤ ε'/2) (b : |x-y*p n| ≤ ε'/2*p n) : |x-v*p n| ≤ ε'*p n := by
    have := mul_le_mul_of_nonneg_right a pp
    rw [← abs_of_nonneg pp,← abs_mul,abs_of_nonneg pp] at this
    have a := abs_le.mp this
    have b := abs_le.mp b
    rw [abs_le]; constructor <;> linarith [a.1,a.2,b.1,b.2]
  have q1 := comb r1 n1
  rw [one_mul] at q1
  have fin := all_sets f (hodd n) D q1 (comb r2 n2) w o
  have : 10*ε' = ε := by unfold ε'; ring
  rwa [this] at fin

theorem profile_long {n k : ℕ} (hk : 2 ≤ k) {g : Perm (Fin n)} (h : g.cycleType = {k}) :
    k ≤ n ∧ SignCharacter.profile g = longProfile k (n-k) := by
  have s : g.support.card = k := by rw [← g.sum_cycleType,h]; simp
  have le : k ≤ n := by
    have := card_le_univ g.support
    rwa [s,Fintype.card_fin] at this
  refine ⟨le,?_⟩
  funext i
  unfold SignCharacter.profile longProfile
  rw [Perm.parts_partition,h,s,Fintype.card_fin,Multiset.count_add,Multiset.count_replicate,
    Multiset.count_singleton]
  by_cases h1 : i = 1
  · subst h1; simp; omega
  · rw [if_neg (Ne.symm h1),if_neg h1,add_zero]

theorem count_transfer {n k : ℕ} (hk : 2 ≤ k) {g : Perm (Fin n)} (h : g.cycleType = {k}) :
    Nat.card {χ // χ ∈ Irr (Perm (Fin n))} = p n ∧
    Nat.card {χ // χ ∈ Irr (Perm (Fin n)) ∧ χ g = 0} =
      ((beads n n).filter fun B => total k B = 0).card ∧
    Nat.card {χ // χ ∈ Irr (Perm (Fin n)) ∧ 0 < (χ g).re} =
      ((beads n n).filter fun B => 0 < total k B).card ∧
    Nat.card {χ // χ ∈ Irr (Perm (Fin n)) ∧ (χ g).re < 0} =
      ((beads n n).filter fun B => total k B < 0).card := by
  obtain ⟨le,pr⟩ := profile_long hk h
  obtain ⟨Φ,hΦ⟩ := irr_beads (n:=n) (by omega)
  have val (B : {B // B ∈ beads n n}) : ∃ c : ℝ, 0 < c ∧
      (Φ B).1 g = ((c*total k B.1 : ℝ) : ℂ) := hΦ B k (n-k) g hk (by omega) pr
  have tr (P : ℂ → Prop) (Q : ℝ → Prop) (hPQ : ∀ c x : ℝ, 0 < c → (P ((c*x : ℝ):ℂ) ↔ Q x)) :
      Nat.card {χ // χ ∈ Irr (Perm (Fin n)) ∧ P (χ g)} =
        ((beads n n).filter fun B => Q (total k B)).card := by
    rw [← Fintype.card_coe,← Nat.card_eq_fintype_card]
    symm
    refine Nat.card_congr ?_
    refine (Equiv.subtypeEquivRight fun B => mem_filter).trans ?_
    refine (Equiv.subtypeSubtypeEquivSubtypeInter (fun B => B ∈ beads n n)
      (fun B => Q (total k B))).symm.trans ?_
    refine Equiv.trans ?_ (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun χ => χ ∈ Irr (Perm (Fin n))) (fun χ => P (χ g)))
    refine Φ.subtypeEquiv fun B => ?_
    obtain ⟨c,c0,e⟩ := val B
    rw [e]; exact (hPQ c _ c0).symm
  refine ⟨?_,tr (fun z => z = 0) (fun x => x = 0) fun c x c0 => ?_,
    tr (fun z => 0 < z.re) (fun x => 0 < x) fun c x c0 => ?_,
    tr (fun z => z.re < 0) (fun x => x < 0) fun c x c0 => ?_⟩
  · rw [← beads_count (le_refl n),← Fintype.card_coe,← Nat.card_eq_fintype_card]
    exact (Nat.card_congr Φ).symm
  · beta_reduce; rw [Complex.ofReal_eq_zero,mul_eq_zero,or_iff_right c0.ne']
  · beta_reduce; rw [Complex.ofReal_re]; exact mul_pos_iff_of_pos_left c0
  · beta_reduce; rw [Complex.ofReal_re]; exact ⟨fun h => by_contra fun k => absurd h (not_lt.mpr (mul_nonneg c0.le (not_lt.mp k))), mul_neg_of_pos_of_neg c0⟩

end Long

/-- **Columns with one long odd cycle.** Let `k n` be odd numbers with `k n · π/√(6n) → κ > 0`.
For large `n` and every cycle `g` of length `k n` in the symmetric group on `n` letters, the share of the
irreducible characters that are positive at `g` is close to `(1 + e^(-κ))/2`, the share of the
negative ones to `(1 - e^(-κ))/2`, and the share of the zeros to `0`. -/
theorem odd_long_column {κ : ℝ} (hκ : 0 < κ) (k : ℕ → ℕ) (hodd : ∀ n, Odd (k n))
    (hk : Tendsto (fun n : ℕ => (k n:ℝ)*(π/√(6*n))) atTop (𝓝 κ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ g : Perm (Fin n), g.cycleType = {k n} →
      |(Nat.card {χ // χ ∈ Irr (Perm (Fin n)) ∧ 0 < (χ g).re} : ℝ) /
        Nat.card {χ // χ ∈ Irr (Perm (Fin n))} - (1+exp (-κ))/2| < ε ∧
      |(Nat.card {χ // χ ∈ Irr (Perm (Fin n)) ∧ (χ g).re < 0} : ℝ) /
        Nat.card {χ // χ ∈ Irr (Perm (Fin n))} - (1-exp (-κ))/2| < ε ∧
      (Nat.card {χ // χ ∈ Irr (Perm (Fin n)) ∧ χ g = 0} : ℝ) /
        Nat.card {χ // χ ∈ Irr (Perm (Fin n))} < ε := by
  have hk' : Tendsto (fun n => Long.rate n*k n) atTop (𝓝 κ) := by
    refine hk.congr fun n => ?_
    unfold Long.rate OPAC038.Limit.alpha
    rw [sqrt_mul (by norm_num)]
    ring
  filter_upwards [Long.bead_law hκ hodd hk' (show 0 < ε/2 by positivity),
    hk'.eventually_const_lt hκ,Long.rate_zero.eventually_le_const hκ,
    hk'.eventually_const_le (show κ/2 < κ by linarith),
    Long.rate_zero.eventually_le_const (show 0 < κ/4 by positivity),
    eventually_gt_atTop 0] with n h _ _ h2 h3 hn g hg
  have r := Long.rate_pos hn
  have k2 : 2 ≤ k n := by
    have : (2:ℝ) ≤ k n := by
      by_contra x
      have := mul_lt_mul_of_pos_left (not_le.mp x) r
      linarith
    exact_mod_cast this
  obtain ⟨e1,e2,e3,e4⟩ := Long.count_transfer k2 hg
  have pp := OPAC038.Limit.positive_p n
  rw [e1,e2,e3,e4]
  obtain ⟨a,b,c⟩ := h
  have half {x v : ℝ} (h : |x-v*OPAC038.Singletons.p n| ≤ ε/2*OPAC038.Singletons.p n) :
      |x/OPAC038.Singletons.p n - v| < ε := by
    have : x/OPAC038.Singletons.p n - v =
        (x-v*OPAC038.Singletons.p n)/OPAC038.Singletons.p n := by
      rw [sub_div,mul_div_cancel_right₀ _ pp.ne']
    rw [this,abs_div,abs_of_pos pp]
    exact ((div_le_iff₀ pp).mpr h).trans_lt (by linarith)
  refine ⟨half b,half c,?_⟩
  exact ((div_le_iff₀ pp).mpr a).trans_lt (by linarith)

end SignLaws
#print axioms SignLaws.odd_long_column
