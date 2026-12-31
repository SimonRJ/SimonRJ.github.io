import SignLaws.LongFit
import Mathlib.Data.Real.Sign

/-!
# The signs for almost all bead sets

For one `n` the numbers of positive, zero and negative sums are compared with the sums over the
leading places.
-/
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace SignLaws.Long
open OPAC038 OPAC038.Singletons OPAC038.Tilt.ExactDegree

variable {n k E : ℕ} {T' T : ℝ}

/-- The sum over all hooks. -/
def total (k : ℕ) (B : Finset ℕ) : ℝ := ∑ x ∈ B, hook B k x

/-- A bead set with an excited place beyond the window. -/
def outer (n : ℕ) (B : Finset ℕ) : Prop := ∃ j < 2*n, exc n j B ∧ hi n ≤ dst n j

theorem outer_rare {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    (((beads n n).filter (outer n)).card : ℝ) ≤ ε*p n := by
  obtain ⟨C,hC,up⟩ := hits_upper
  have small : Tendsto (fun n => C*(4*(1/sc n))) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ)).div_atTop sc_top).const_mul 4).const_mul C
  filter_upwards [up,far_sum,small.eventually_le_const hε,sc_top.eventually_ge_atTop 1,
    eventually_gt_atTop 0] with n h1 h2 h3 h4 hn
  have r := rate_pos hn
  have sp : 0 < sc n := by linarith
  set F := (range (2*n)).filter fun i => log (sc n) - (-(2*log (sc n))) ≤ rate n*|site n i|
  have sub : (beads n n).filter (outer n) ⊆
      F.biUnion fun j => (beads n n).filter fun B => ∀ i ∈ ({j}:Finset ℕ), exc n i B := by
    intro B hB
    obtain ⟨hB,j,hj,he,hd⟩ := mem_filter.mp hB
    refine mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,?_⟩,mem_filter.mpr ⟨hB,?_⟩⟩
    · unfold hi at hd
      have : 3*log (sc n)/rate n - 1/2 < dst n j := Int.floor_lt.mp (by omega)
      rw [dst_site]
      have : 3*log (sc n)/rate n < dst n j + 1/2 := by linarith
      rw [div_lt_iff₀' r] at this
      linarith
    · intro i hi'; rw [mem_singleton.mp hi']; exact he
  have a : (((beads n n).filter (outer n)).card : ℝ) ≤ ∑ j ∈ F, (hits n {j}:ℝ) := by
    exact_mod_cast (card_le_card sub).trans card_biUnion_le
  refine a.trans ((sum_le_sum fun j _ => h1 {j}).trans ?_)
  simp_rw [prod_singleton]
  rw [← sum_mul,← mul_sum]
  refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (h2 _) hC.le).trans
    (le_trans ?_ h3)) (Nat.cast_nonneg _)
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hC.le
  rw [exp_neg,← one_div]
  apply one_div_le_one_div_of_le sp
  rw [two_mul,exp_add,exp_log sp]
  nlinarith

/-- From leading in the window to leading among all places. -/
theorem lead_all (f : Fit n k E T' T) {i : ℕ} (hi' : i ∈ win n T') {B : Finset ℕ}
    (hB : B ∈ beads n n) (ho : ¬ outer n B) (h : LeadW n k E T i B) : Lead n k E i B := by
  refine ⟨h.1,fun j ne e => ?_,fun e => (h.2 _ (mate_win f hi') e).2 rfl⟩
  obtain ⟨-,d,-⟩ := (mem_win f.npos).mp hi'
  have := f.room
  have := f.Ek
  have j2 : j < 2*n := by
    by_contra x
    unfold exc at e
    rw [if_pos (by omega)] at e
    exact x (mem_range.mp (beads_sub hB e))
  have top : dst n j < hi n := by
    by_contra x
    exact ho ⟨j,j2,e,not_lt.mp x⟩
  by_cases l : lo n T ≤ dst n j
  · exact (h.2 j (mem_sdiff.mpr ⟨(mem_win f.npos).mpr ⟨j2,l,top⟩,by rwa [mem_singleton]⟩) e).1
  · omega

/-- The conditions for the domination by the leading hook. -/
def Dominates (n k E : ℕ) (T' : ℝ) : Prop :=
  ∀ B ∈ beads n n, ¬ wild n B → ∀ i ∈ win n T', Lead n k E i B → 0 < sign n k i B * total k B

theorem one_set (f : Fit n k E T' T) (hk : Odd k) (dom : Dominates n k E T')
    {B : Finset ℕ} (hB : B ∈ beads n n) :
    |∑ i ∈ win n T', pr n T (c2 n k E) i B - Real.sign (total k B)| +
        (if total k B = 0 then 1 else 0) ≤
      3*(1-∑ i ∈ win n T', pr n T (c1 n k E) i B) +
        3*(if wild n B ∨ outer n B then 1 else 0) := by
  have sg (x : ℝ) : |Real.sign x| + (if x = 0 then 1 else 0) = 1 := by
    rcases lt_trichotomy x 0 with h|h|h
    · rw [Real.sign_of_neg h,if_neg h.ne]; norm_num
    · rw [h,Real.sign_zero,if_pos rfl]; norm_num
    · rw [Real.sign_of_pos h,if_neg h.ne']; norm_num
  by_cases ex : ∃ i ∈ win n T', LeadW n k E T i B
  · obtain ⟨i,hi',l⟩ := ex
    have o1 : ∑ i ∈ win n T', pr n T (c1 n k E) i B = 1 := by
      rw [sum_eq_single_of_mem i hi' fun j hj ne => ?_,pr_one,if_pos l]
      rw [pr_one,if_neg fun l' => ne (lead_unique f hj hi' l' l)]
    have o2 : ∑ i ∈ win n T', pr n T (c2 n k E) i B =
        (-1)^((inside n k i).filter fun j => exc n j B).card := by
      rw [sum_eq_single_of_mem i hi' fun j hj ne => ?_,pr_two f hi',if_pos l]
      rw [pr_two f hj,if_neg fun l' => ne (lead_unique f hj hi' l' l)]
    rw [o1,o2]
    set m := ((inside n k i).filter fun j => exc n j B).card
    have ab : |(-1:ℝ)^m| = 1 := by rw [abs_pow,abs_neg,abs_one,one_pow]
    by_cases bad : wild n B ∨ outer n B
    · rw [if_pos bad]
      have := sg (total k B)
      have := abs_sub (( -1:ℝ)^m) (Real.sign (total k B))
      linarith
    · rw [if_neg bad]
      push_neg at bad
      have d := dom B hB bad.1 i hi' (lead_all f hi' hB bad.2 l)
      have s : sign n k i B = (-1)^m := by
        unfold sign
        have : Even (k-1) := by obtain ⟨j,rfl⟩ := hk; exact ⟨j,by omega⟩
        rw [this.neg_one_pow,ite_self,one_mul]
      rw [s] at d
      have ne : total k B ≠ 0 := by intro e; rw [e,mul_zero] at d; exact lt_irrefl _ d
      rw [if_neg ne]
      rcases neg_one_pow_eq_or ℝ m with e|e
      · rw [e] at d ⊢; rw [Real.sign_of_pos (by linarith)]; norm_num
      · rw [e] at d ⊢; rw [Real.sign_of_neg (by linarith)]; norm_num
  · push_neg at ex
    have o1 : ∑ i ∈ win n T', pr n T (c1 n k E) i B = 0 :=
      sum_eq_zero fun i hi' => by rw [pr_one,if_neg (ex i hi')]
    have o2 : ∑ i ∈ win n T', pr n T (c2 n k E) i B = 0 :=
      sum_eq_zero fun i hi' => by rw [pr_two f hi',if_neg (ex i hi')]
    rw [o1,o2,zero_sub,abs_neg,sg]
    split_ifs <;> norm_num

/-- The comparison of the numbers of signs with the sums over the leading places. -/
theorem all_sets (f : Fit n k E T' T) (hk : Odd k) (dom : Dominates n k E T') {ε v : ℝ}
    (h1 : |∑ i ∈ win n T', wsum n T {i} (fun j => -c1 n k E i j) - p n| ≤ ε*p n)
    (h2 : |∑ i ∈ win n T', wsum n T {i} (fun j => -c2 n k E i j) - v*p n| ≤ ε*p n)
    (h3 : (((beads n n).filter (wild n)).card : ℝ) ≤ ε*p n)
    (h4 : (((beads n n).filter (outer n)).card : ℝ) ≤ ε*p n) :
    (((beads n n).filter fun B => total k B = 0).card : ℝ) ≤ 10*ε*p n ∧
    |(((beads n n).filter fun B => 0 < total k B).card : ℝ) - (1+v)/2*p n| ≤ 10*ε*p n ∧
    |(((beads n n).filter fun B => total k B < 0).card : ℝ) - (1-v)/2*p n| ≤ 10*ε*p n := by
  have s := sum_le_sum fun B hB => one_set f hk dom hB
  have e1 (c : ℕ → ℕ → ℝ) : ∑ B ∈ beads n n, ∑ i ∈ win n T', pr n T c i B =
      ∑ i ∈ win n T', wsum n T {i} (fun j => -c i j) := by
    rw [sum_comm]; exact sum_congr rfl fun i _ => pr_sum c i
  have cn : ((beads n n).card : ℝ) = p n := by rw [beads_count le_rfl]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_sub_distrib,e1,sum_const,
    nsmul_eq_mul,mul_one,cn,sum_boole,sum_boole] at s
  have b : (((beads n n).filter fun B => wild n B ∨ outer n B).card : ℝ) ≤ 2*(ε*p n) := by
    rw [filter_or]
    have : (((beads n n).filter (wild n) ∪ (beads n n).filter (outer n)).card : ℝ) ≤
        ((beads n n).filter (wild n)).card + ((beads n n).filter (outer n)).card := by
      exact_mod_cast card_union_le _ _
    linarith
  have t : |∑ B ∈ beads n n, ∑ i ∈ win n T', pr n T (c2 n k E) i B -
      ∑ B ∈ beads n n, Real.sign (total k B)| ≤
      ∑ B ∈ beads n n, |∑ i ∈ win n T', pr n T (c2 n k E) i B - Real.sign (total k B)| := by
    rw [← sum_sub_distrib]; exact abs_sum_le_sum_abs _ _
  rw [e1] at t
  have sp : ∑ B ∈ beads n n, Real.sign (total k B) =
      (((beads n n).filter fun B => 0 < total k B).card : ℝ) -
      (((beads n n).filter fun B => total k B < 0).card : ℝ) := by
    rw [← sum_boole,← sum_boole,← sum_sub_distrib]
    refine sum_congr rfl fun B _ => ?_
    rcases lt_trichotomy (total k B) 0 with h|h|h
    · rw [Real.sign_of_neg h,if_neg h.not_lt,if_pos h]; norm_num
    · rw [h,Real.sign_zero]; simp
    · rw [Real.sign_of_pos h,if_pos h,if_neg h.not_lt]; norm_num
  have al : (((beads n n).filter fun B => total k B = 0).card : ℝ) +
      (((beads n n).filter fun B => 0 < total k B).card : ℝ) +
      (((beads n n).filter fun B => total k B < 0).card : ℝ) = p n := by
    rw [← cn,← sum_boole,← sum_boole,← sum_boole,← sum_add_distrib,← sum_add_distrib,
      card_eq_sum_ones,Nat.cast_sum]
    refine sum_congr rfl fun B _ => ?_
    rcases lt_trichotomy (total k B) 0 with h|h|h
    · rw [if_neg h.ne,if_neg h.not_lt,if_pos h]; norm_num
    · rw [h]; simp
    · rw [if_neg h.ne',if_pos h,if_neg h.not_lt]; norm_num
  rw [sp] at t
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp h2
  have Z0 : (0:ℝ) ≤ ((beads n n).filter fun B => total k B = 0).card := Nat.cast_nonneg _
  have D0 := abs_nonneg (∑ i ∈ win n T', wsum n T {i} (fun j => -c2 n k E i j) -
    ((((beads n n).filter fun B => 0 < total k B).card : ℝ) -
      (((beads n n).filter fun B => total k B < 0).card : ℝ)))
  set D := |∑ i ∈ win n T', wsum n T {i} (fun j => -c2 n k E i j) -
    ((((beads n n).filter fun B => 0 < total k B).card : ℝ) -
      (((beads n n).filter fun B => total k B < 0).card : ℝ))| with hD
  have a3 := abs_le.mp hD.ge
  refine ⟨by linarith,?_,?_⟩ <;> rw [abs_le] <;> constructor <;>
    linarith [a1.1,a1.2,a2.1,a2.2,a3.1,a3.2]

end SignLaws.Long
