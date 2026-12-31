import SignLaws.LongPairs
import SignLaws.LongColumn

/-!
# Columns with one long cycle of even length

If `k` is even and `k/s - log s - log log s` tends to `b`, where `s = √(6n)/π`, then the share of the
zeros in the column of a cycle of length `k` tends to `P = exp(-e^(-b))`, and the shares of the
two signs tend to `(1 - P)/2`.
-/
noncomputable section
open Finset Real Filter Topology Equiv
open scoped Classical Nat
namespace SignLaws.Long
open OPAC038 OPAC038.Singletons OPAC038.Tilt.ExactDegree
open OPAC038.Limit (alpha alpha_pos positive_p grow_sqrt)

variable {b : ℝ} {k : ℕ → ℕ}

theorem noise : Tendsto (fun n : ℕ => (4*(n:ℝ)^(3/8:ℝ) + 2 + log (2*n))/√(n:ℝ)) atTop (𝓝 0) := by
  have cast := tendsto_natCast_atTop_atTop (R:=ℝ)
  have a : Tendsto (fun n : ℕ => (n:ℝ)^(3/8:ℝ)/√(n:ℝ)) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/8 by norm_num)).comp cast
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have np : (0:ℝ) < n := by exact_mod_cast hn
    simp only [Function.comp]
    rw [sqrt_eq_rpow,← rpow_sub np]; norm_num
  have c : Tendsto (fun n : ℕ => (2+log 2)/√(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop grow_sqrt
  have d : Tendsto (fun n : ℕ => log (n:ℝ)/√(n:ℝ)) atTop (𝓝 0) := by
    have := log_small 1 (show (0:ℝ) < 1/2 by norm_num)
    refine this.congr fun n => ?_
    rw [rpow_one,sqrt_eq_rpow]
  have := ((a.const_mul 4).add c).add d
  rw [mul_zero,add_zero,add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have np : (0:ℝ) < n := by exact_mod_cast hn
  rw [log_mul two_ne_zero np.ne']; ring

theorem even_facts (hk : EvenScale k b) (c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∀ᶠ n : ℕ in atTop, 0 < hi n ∧ hi n ≤ (4*k n : ℕ) ∧ 4*lengthScale n+1 ≤ k n ∧
      ⌊δ*k n⌋₊ ≤ k n ∧
      4*(n:ℝ)^(3/8:ℝ) + 2 + log (2*n) ≤ c*((⌊δ*k n⌋₊:ℝ)*(⌊δ*k n⌋₊:ℝ))/hi n := by
  have a0 := alpha_pos
  have K0 : 0 < c*δ^2/16 := by positivity
  filter_upwards [(scale_ratio hk).eventually_const_le (show (9/10:ℝ) < 1 by norm_num),
    log_sc.eventually_ge_atTop 1,rate_zero.eventually_le_const one_pos,
    (scale_top hk).eventually_ge_atTop (17*alpha),(k_top hk).eventually_ge_atTop 3,
    ((k_top hk).const_mul_atTop hδ).eventually_ge_atTop 2,noise.eventually_le_const K0,
    grow_sqrt.eventually_ge_atTop 1,eventually_gt_atTop 0]
    with n h1 h2 h3 h4 h5 h6 h7 h8 hn
  have r := rate_pos hn
  have l0 : 0 < log (sc n) := by linarith
  have r0 : (0:ℝ) < √(n:ℝ) := by linarith
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have hp : 0 < hi n := by
    unfold hi
    have : 0 ≤ ⌊3*log (sc n)/rate n - 1/2⌋ := by
      rw [Int.floor_nonneg,sub_nonneg,le_div_iff₀ r]; linarith
    omega
  have hu : (hi n:ℝ) ≤ 4*k n := by
    unfold hi
    push_cast
    have a := Int.floor_le (3*log (sc n)/rate n - 1/2)
    have : 3*log (sc n)/rate n ≤ 10/3*k n := by
      rw [div_le_iff₀ r]
      rw [le_div_iff₀ l0] at h1
      linarith
    linarith
  have ks : 17*√(n:ℝ) ≤ k n := by
    unfold rate at h4
    rw [div_mul_eq_mul_div,le_div_iff₀ r0] at h4
    have : alpha*(17*√(n:ℝ)) ≤ alpha*k n := by linarith
    exact le_of_mul_le_mul_left this a0
  refine ⟨hp,?_,?_,?_,?_⟩
  · have : (hi n:ℝ) ≤ ((4*k n:ℕ):ℝ) := by push_cast; exact hu
    exact_mod_cast this
  · have l4 : (lengthScale n:ℝ) ≤ 4*√n := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,sq_sqrt np.le]
      have : (lengthScale n:ℝ)^2 ≤ 16*n := by exact_mod_cast length_sq n
      linarith
    have : 4*(lengthScale n:ℝ)+1 ≤ k n := by linarith
    exact_mod_cast this
  · apply Nat.floor_le_of_le
    have : (0:ℝ) ≤ k n := Nat.cast_nonneg _
    nlinarith
  · have f : δ*k n/2 ≤ (⌊δ*k n⌋₊:ℝ) := by
      have := Nat.lt_floor_add_one (δ*k n); linarith
    have f0 : 0 ≤ δ*k n/2 := by linarith
    have hp' : (0:ℝ) < hi n := by exact_mod_cast hp
    have k0 : (0:ℝ) < k n := by linarith
    rw [div_le_iff₀ r0] at h7
    refine h7.trans ?_
    rw [le_div_iff₀ hp']
    calc c*δ^2/16*√(n:ℝ)*hi n ≤ c*δ^2/16*k n*(4*k n) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) K0.le) hu hp'.le (by positivity)
      _ = c*((δ*k n/2)*(δ*k n/2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul f f f0 (f0.trans f)) hc.le

/-- The zeros for bead sets. -/
theorem even_zeros (hk : EvenScale k b) :
    Tendsto (fun n => (((beads n n).filter fun B => total (k n) B = 0).card : ℝ)/p n) atTop
      (𝓝 (exp (-exp (-b)))) := by
  obtain ⟨c,hc,dom⟩ := one_dominates
  have extra : Tendsto (fun n => (((beads n n).filter fun B =>
      total (k n) B = 0 ∧ (rem (k n) B).card ≠ 0).card : ℝ)/p n) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set W := exp (-b)^2+1
    have W0 : 0 < W := by positivity
    set δ := min 1 (ε/(256*W))
    have δ0 : 0 < δ := lt_min one_pos (by positivity)
    have δ2 : 64*δ*W ≤ ε/4 := by
      have := min_le_right 1 (ε/(256*W))
      calc _ ≤ 64*(ε/(256*W))*W := by gcongr
        _ = ε/4 := by field_simp; ring
    refine eventually_atTop.mp ?_
    filter_upwards [dom,even_facts hk c δ hc δ0 (min_le_left _ _),
      wild_rare (show 0 < ε/4 by positivity),outer_rare (show 0 < ε/4 by positivity),
      (pow_ratio hk 2).eventually_le_const (show exp (-b)^2 < W by unfold W; linarith)]
      with n dom ⟨f1,f2,f3,f4,f5⟩ h1 h2 h3
    have pp := positive_p n
    have s := zeros_split (n:=n) (k:=k n) (E:=⌊δ*k n⌋₊) (by omega) f1 (4*k n) f2
      fun B hB w o x hx hs => dom B hB w o _ _ x f3 f4 f5 hx hs
    have s : (((beads n n).filter fun B =>
        total (k n) B = 0 ∧ (rem (k n) B).card ≠ 0).card : ℝ) ≤
        ((beads n n).filter (wild n)).card + ((beads n n).filter (outer n)).card +
        2*(4*k n)*(4*(⌊δ*k n⌋₊:ℝ)*2)*p (n-2*k n) := by exact_mod_cast s
    have g : (⌊δ*k n⌋₊:ℝ) ≤ δ*k n := Nat.floor_le (by positivity)
    have q0 : (0:ℝ) ≤ p (n-2*k n) := Nat.cast_nonneg _
    have t : 2*(4*k n)*(4*(⌊δ*k n⌋₊:ℝ)*2)*p (n-2*k n) ≤ ε/4*p n := by
      rw [← mul_div_assoc,div_le_iff₀ pp] at h3
      calc _ ≤ 2*(4*(k n:ℝ))*(4*(δ*k n)*2)*p (n-2*k n) := by gcongr
        _ = 64*δ*((k n:ℝ)^2*p (n-2*k n)) := by ring
        _ ≤ 64*δ*(W*p n) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 64*δ*W*p n := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right δ2 pp.le
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ pp]
    have := mul_pos hε pp
    linarith
  have := (no_hook hk).add extra
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [(k_top hk).eventually_ge_atTop 1] with n hn
  have k0 : 0 < k n := by exact_mod_cast (show (0:ℝ) < k n by linarith)
  rw [← add_div]
  congr 1
  rw [← Nat.cast_add,← card_union_of_disjoint]
  · congr 2
    ext B
    simp only [mem_union,mem_filter]
    constructor
    · rintro (⟨a,h⟩|⟨a,h,-⟩)
      · refine ⟨a,sum_eq_zero fun x hx => hook_zero k0 ?_⟩
        by_contra t
        push_neg at t
        have : x ∈ rem (k n) B := mem_filter.mpr ⟨hx,t⟩
        rw [card_eq_zero.mp h] at this
        exact not_mem_empty _ this
      · exact ⟨a,h⟩
    · rintro ⟨a,h⟩
      by_cases t : (rem (k n) B).card = 0
      · exact Or.inl ⟨a,t⟩
      · exact Or.inr ⟨a,h,t⟩
  · rw [disjoint_left]
    intro B h1 h2
    exact (mem_filter.mp h2).2.2 (mem_filter.mp h1).2

end Long

/-- **Columns with one long even cycle.** Let `k n` be even numbers, put `s = √(6n)/π`, and
let `k n/s - log s - log log s → b`. For large `n` and every cycle `g` of length `k n` in the symmetric
group on `n` letters, the share of the irreducible characters with the value zero at `g` is close to
`exp(-e^(-b))`, and the shares of the positive and of the negative ones are close to half of the
rest. -/
theorem even_long_column (b : ℝ) (k : ℕ → ℕ) (heven : ∀ n, Even (k n))
    (hk : Tendsto (fun n : ℕ => (k n:ℝ)/(√(6*n)/π) - log (√(6*n)/π) - log (log (√(6*n)/π)))
      atTop (𝓝 b)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ g : Perm (Fin n), g.cycleType = {k n} →
      |(Nat.card {χ // χ ∈ Irr (Perm (Fin n)) ∧ 0 < (χ g).re} : ℝ) /
        Nat.card {χ // χ ∈ Irr (Perm (Fin n))} - (1-exp (-exp (-b)))/2| < ε ∧
      |(Nat.card {χ // χ ∈ Irr (Perm (Fin n)) ∧ (χ g).re < 0} : ℝ) /
        Nat.card {χ // χ ∈ Irr (Perm (Fin n))} - (1-exp (-exp (-b)))/2| < ε ∧
      |(Nat.card {χ // χ ∈ Irr (Perm (Fin n)) ∧ χ g = 0} : ℝ) /
        Nat.card {χ // χ ∈ Irr (Perm (Fin n))} - exp (-exp (-b))| < ε := by
  have hs (n : ℕ) : √(6*n)/π = Long.sc n := by
    unfold Long.sc OPAC038.Limit.alpha
    rw [sqrt_mul (by norm_num),div_div_eq_mul_div,mul_comm]
  have hk' : Long.EvenScale k b := by
    refine hk.congr fun n => ?_
    rw [hs,Long.sc_rate]; ring
  have z := (Metric.tendsto_atTop.mp (Long.even_zeros hk') ε hε)
  filter_upwards [eventually_atTop.mpr z,(Long.k_top hk').eventually_ge_atTop 2] with n h h2 g hg
  have k2 : 2 ≤ k n := by exact_mod_cast h2
  obtain ⟨e1,e2,e3,e4⟩ := Long.count_transfer k2 hg
  have pp := OPAC038.Limit.positive_p n
  have sg : Perm.sign g = -1 := by
    rw [Perm.sign_of_cycleType,hg]
    simp only [Multiset.sum_singleton,Multiset.card_singleton]
    exact (heven n).add_one.neg_one_pow
  have bal := odd_column sg
  rw [e3,e4] at bal
  rw [e1,e2,e3,e4,bal]
  rw [Real.dist_eq] at h
  have tot : (((Long.beads n n).filter fun B => 0 < Long.total (k n) B).card : ℝ)/OPAC038.Singletons.p n =
      (1-(((Long.beads n n).filter fun B => Long.total (k n) B = 0).card : ℝ)/
        OPAC038.Singletons.p n)/2 := by
    have a := filter_card_add_filter_neg_card_eq_card (s:=Long.beads n n)
      (fun B => Long.total (k n) B = 0)
    have c : ((Long.beads n n).filter fun B => ¬ Long.total (k n) B = 0).card =
        ((Long.beads n n).filter fun B => Long.total (k n) B < 0).card +
        ((Long.beads n n).filter fun B => 0 < Long.total (k n) B).card := by
      rw [← card_union_of_disjoint]
      · congr 1
        ext B
        simp only [mem_union,mem_filter,← and_or_left]
        exact and_congr_right fun _ => lt_or_lt_iff_ne.symm
      · rw [disjoint_left]
        intro B h1 h2
        exact lt_asymm (mem_filter.mp h1).2 (mem_filter.mp h2).2
    rw [Long.beads_count le_rfl,c,bal] at a
    have a : (((Long.beads n n).filter fun B => Long.total (k n) B = 0).card : ℝ) +
        (((Long.beads n n).filter fun B => 0 < Long.total (k n) B).card +
         ((Long.beads n n).filter fun B => 0 < Long.total (k n) B).card) =
        OPAC038.Singletons.p n := by exact_mod_cast a
    rw [← a] at pp ⊢
    field_simp; ring
  rw [tot]
  have h' := abs_lt.mp h
  refine ⟨?_,?_,h⟩ <;> rw [abs_lt] <;> constructor <;> linarith [h'.1,h'.2]

end SignLaws
#print axioms SignLaws.even_long_column
