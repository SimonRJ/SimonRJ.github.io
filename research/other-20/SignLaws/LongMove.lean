import SignLaws.LongDev
import SignLaws.LongRatio

/-!
# Bead sets with prescribed beads and holes far from the middle

A place `i ≥ n` is excited if it carries a bead, a place `i < n` if it carries none. Moving a bead
in or out changes the number and the sum of the beads, and the energy drops by the distance
of the place from the middle. So the number of the bead sets with prescribed excited places is
again governed by the partition numbers.
-/
noncomputable section
open Finset Real Filter Topology
open scoped Classical symmDiff
namespace SignLaws.Long
open OPAC038 OPAC038.Singletons OPAC038.Limit

variable {n : ℕ}

/-- The finite sets with `r` elements and the sum `σ`. -/
def fam (r σ : ℤ) : Finset (Finset ℕ) :=
  (range (σ.toNat+1)).powerset.filter fun D => (D.card : ℤ) = r ∧ ∑ i ∈ D, (i:ℤ) = σ

theorem mem_fam {r σ : ℤ} {D : Finset ℕ} :
    D ∈ fam r σ ↔ (D.card : ℤ) = r ∧ ∑ i ∈ D, (i:ℤ) = σ := by
  unfold fam
  rw [mem_filter,mem_powerset]
  refine ⟨fun h => h.2,fun h => ⟨fun i hi => ?_,h⟩⟩
  have := single_le_sum (f:=fun i : ℕ => (i:ℤ)) (fun i _ => Int.ofNat_nonneg i) hi
  dsimp only at this
  rw [h.2] at this
  rw [mem_range]
  omega

theorem stair_cast (r : ℕ) : (stair r : ℝ) = (r:ℝ)*(r-1)/2 := by
  unfold stair
  induction r with
  | zero => simp
  | succ r ih => rw [sum_range_succ,Nat.cast_add,ih]; push_cast; ring

theorem fam_beads (r m : ℕ) : fam r (m+stair r) = beads r m := by
  ext D
  rw [mem_fam,mem_beads]
  refine and_congr Nat.cast_inj ?_
  rw [← Nat.cast_sum]
  exact_mod_cast Iff.rfl

/-- The energy of a set with `r` beads and the sum `σ`. -/
def en (n : ℕ) (r σ : ℤ) : ℝ := σ + r*(1/2-n) + (n:ℝ)^2/2

theorem en_beads (r m : ℕ) : en n r (m+stair r) = m + ((r:ℝ)-n)^2/2 := by
  unfold en; push_cast; rw [stair_cast]; ring

theorem fam_cases (r σ : ℤ) : fam r σ = ∅ ∨ ∃ r' m : ℕ, r = r' ∧ σ = m + stair r' := by
  rcases (fam r σ).eq_empty_or_nonempty with h|⟨D,hD⟩
  · exact Or.inl h
  · obtain ⟨c,s⟩ := mem_fam.mp hD
    right
    have := stair_le D
    refine ⟨D.card,∑ i ∈ D, i - stair D.card,c.symm,?_⟩
    rw [← s,Nat.cast_sub this]; push_cast; ring

theorem fam_upper : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ r σ : ℤ,
    ((fam r σ).card : ℝ) ≤ C*exp (rate n*(en n r σ - n))*p n := by
  obtain ⟨C,n₀,hC,h1,h⟩ := Line.line
  refine ⟨C,hC,eventually_atTop.mpr ⟨n₀,fun n hn r σ => ?_⟩⟩
  have pp := positive_p n
  rcases fam_cases r σ with e|⟨r,m,rfl,rfl⟩
  · rw [e,card_empty]; push_cast; positivity
  rw [fam_beads,en_beads]
  have a : ((beads r m).card : ℝ) ≤ p m := by
    rw [beads_short]
    have : (short r m).card ≤ (short m m).card := by
      rw [short_all le_rfl]
      refine (card_le_card (filter_subset _ _)).trans_eq ?_
      rw [CycleWeights.rows,List.toFinset_card_of_nodup (columns_nd m)]; rfl
    rw [short_all le_rfl] at this
    exact_mod_cast this
  refine a.trans ((h n hn m).trans ?_)
  have rp := rate_pos (n:=n) (by omega)
  gcongr
  rw [mul_sub alpha,sub_div,mul_div_right_comm,mul_div_right_comm]
  change rate n*m-rate n*n ≤ _
  have : 0 ≤ rate n*(((r:ℝ)-n)^2/2) := by positivity
  linarith

/-- A place is excited if it is occupied differently from the state of lowest energy. -/
def exc (n i : ℕ) (B : Finset ℕ) : Prop := if n ≤ i then i ∈ B else i ∉ B

/-- The excitations of single places. -/
def turn (n i : ℕ) : ℤ := if n ≤ i then 1 else -1

theorem turn_site (n i : ℕ) : (turn n i:ℝ)*site n i = |site n i| := by
  unfold turn site
  split_ifs with h
  · have : (n:ℝ) ≤ i := by exact_mod_cast h
    rw [abs_of_pos (by linarith)]; push_cast; ring
  · have : (i:ℝ)+1 ≤ n := by exact_mod_cast (not_le.mp h)
    rw [abs_of_neg (by linarith)]; push_cast; ring

/-- The sets with excited places `E` and unexcited places `P`. -/
def part (n : ℕ) (r σ : ℤ) (E P : Finset ℕ) : Finset (Finset ℕ) :=
  (fam r σ).filter fun D => (∀ i ∈ E, exc n i D) ∧ ∀ i ∈ P, ¬ exc n i D

theorem flip_mem (i : ℕ) (D : Finset ℕ) (j : ℕ) :
    j ∈ D ∆ {i} ↔ if j = i then i ∉ D else j ∈ D := by
  rw [mem_symmDiff,mem_singleton]
  split_ifs with h
  · subst h; simp
  · simp [h]

theorem flip_exc_self (i : ℕ) (D : Finset ℕ) : exc n i (D ∆ {i}) ↔ ¬ exc n i D := by
  unfold exc
  split_ifs <;> simp [flip_mem]

theorem flip_exc {i j : ℕ} (h : j ≠ i) (D : Finset ℕ) : exc n j (D ∆ {i}) ↔ exc n j D := by
  unfold exc
  split_ifs <;> simp [flip_mem,h]

theorem flip_fam {r σ : ℤ} {i : ℕ} {D : Finset ℕ} (hD : D ∈ fam r σ) (h : exc n i D) :
    D ∆ {i} ∈ fam (r-turn n i) (σ-turn n i*i) := by
  obtain ⟨c,s⟩ := mem_fam.mp hD
  rw [mem_fam]
  unfold exc at h
  unfold turn
  split_ifs at h ⊢ with q
  · have : D ∆ {i} = D.erase i := by
      ext j; rw [flip_mem,mem_erase]; split_ifs with e
      · subst e; simp [h]
      · simp [e]
    rw [this,card_erase_of_mem h,← c,← s,← add_sum_erase D _ h]
    have := card_pos.mpr ⟨i,h⟩
    constructor
    · omega
    · ring
  · have : D ∆ {i} = insert i D := by
      ext j; rw [flip_mem,mem_insert]; split_ifs with e
      · subst e; simp [h]
      · simp [e]
    rw [this,card_insert_of_not_mem h,sum_insert h,c.symm,s]
    constructor
    · push_cast; ring
    · ring

theorem flip_fam' {r σ : ℤ} {i : ℕ} {D : Finset ℕ} (hD : D ∈ fam (r-turn n i) (σ-turn n i*i))
    (h : ¬ exc n i D) : D ∆ {i} ∈ fam r σ := by
  obtain ⟨c,s⟩ := mem_fam.mp hD
  rw [mem_fam]
  unfold exc at h
  unfold turn at c s
  split_ifs at h c s with q
  · have : D ∆ {i} = insert i D := by
      ext j; rw [flip_mem,mem_insert]; split_ifs with e
      · subst e; simp [h]
      · simp [e]
    rw [this,card_insert_of_not_mem h,sum_insert h,s]
    constructor
    · push_cast; linarith
    · ring
  · rw [not_not] at h
    have : D ∆ {i} = D.erase i := by
      ext j; rw [flip_mem,mem_erase]; split_ifs with e
      · subst e; simp [h]
      · simp [e]
    rw [this,card_erase_of_mem h]
    have := card_pos.mpr ⟨i,h⟩
    rw [← add_sum_erase D _ h] at s
    constructor
    · omega
    · linarith

theorem part_flip {r σ : ℤ} {i : ℕ} {E P : Finset ℕ} (hE : i ∉ E) (hP : i ∉ P) :
    (part n r σ (insert i E) P).card =
      (part n (r-turn n i) (σ-turn n i*i) E (insert i P)).card := by
  have inv (D : Finset ℕ) : (D ∆ {i}) ∆ {i} = D := symmDiff_symmDiff_cancel_right _ _
  refine card_bij' (fun D _ => D ∆ {i}) (fun D _ => D ∆ {i}) ?_ ?_ (fun D _ => inv D)
    fun D _ => inv D
  · intro D hD
    obtain ⟨a,b,c⟩ := mem_filter.mp hD
    refine mem_filter.mpr ⟨flip_fam a (b i (mem_insert_self _ _)),fun j hj => ?_,fun j hj => ?_⟩
    · rw [flip_exc (ne_of_mem_of_not_mem hj hE)]; exact b j (mem_insert_of_mem hj)
    · rcases mem_insert.mp hj with rfl|hj
      · rw [flip_exc_self,not_not]; exact b _ (mem_insert_self _ _)
      · rw [flip_exc (ne_of_mem_of_not_mem hj hP)]; exact c j hj
  · intro D hD
    obtain ⟨a,b,c⟩ := mem_filter.mp hD
    refine mem_filter.mpr ⟨flip_fam' a (c i (mem_insert_self _ _)),fun j hj => ?_,fun j hj => ?_⟩
    · rcases mem_insert.mp hj with rfl|hj
      · rw [flip_exc_self]; exact c _ (mem_insert_self _ _)
      · rw [flip_exc (ne_of_mem_of_not_mem hj hE)]; exact b j hj
    · rw [flip_exc (ne_of_mem_of_not_mem hj hP)]; exact c j (mem_insert_of_mem hj)

theorem en_flip (r σ : ℤ) (i : ℕ) :
    en n (r-turn n i) (σ-turn n i*i) = en n r σ - |site n i| := by
  rw [← turn_site]; unfold en site; push_cast; ring

theorem part_move (E P : Finset ℕ) (h : Disjoint E P) (r σ : ℤ) :
    ∃ r' σ' : ℤ, en n r' σ' = en n r σ - ∑ i ∈ E, |site n i| ∧ |r'-r| ≤ E.card ∧
      (part n r σ E P).card = (part n r' σ' ∅ (P ∪ E)).card := by
  induction E using Finset.induction_on generalizing P r σ with
  | empty => exact ⟨r,σ,by simp,by simp,by simp⟩
  | @insert i E hi ih =>
    rw [disjoint_insert_left] at h
    obtain ⟨r',σ',a,b,c⟩ := ih (insert i P) (by
      rw [disjoint_insert_right]; exact ⟨hi,h.2⟩) (r-turn n i) (σ-turn n i*i)
    refine ⟨r',σ',?_,?_,?_⟩
    · rw [a,en_flip,sum_insert hi]; ring
    · rw [card_insert_of_not_mem hi]
      have : |turn n i| = 1 := by unfold turn; split_ifs <;> simp
      have := abs_le.mp this.le
      rw [abs_le] at b ⊢
      push_cast
      constructor <;> linarith [b.1,b.2,this.1,this.2]
    · rw [part_flip hi h.1,c]
      congr 2
      ext j; simp only [mem_union,mem_insert]; tauto

/-- The number of the bead sets of size `n` with the excited places `E`. -/
def hits (n : ℕ) (E : Finset ℕ) : ℕ := ((beads n n).filter fun B => ∀ i ∈ E, exc n i B).card

theorem hits_part (n : ℕ) (E : Finset ℕ) : hits n E = (part n n (n+stair n) E ∅).card := by
  unfold hits part
  rw [fam_beads]
  congr 1
  ext B; simp

/-- The weight of a place. -/
def q (n i : ℕ) : ℝ := exp (-(rate n*|site n i|))

theorem q_pos (n i : ℕ) : 0 < q n i := exp_pos _

theorem q_prod (n : ℕ) (E : Finset ℕ) :
    ∏ i ∈ E, q n i = exp (-(rate n*∑ i ∈ E, |site n i|)) := by
  unfold q; rw [← exp_sum,mul_sum,sum_neg_distrib]

theorem hits_upper : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ E : Finset ℕ,
    (hits n E : ℝ) ≤ C*(∏ i ∈ E, q n i)*p n := by
  obtain ⟨C,hC,h⟩ := fam_upper
  refine ⟨C,hC,h.mono fun n h E => ?_⟩
  obtain ⟨r',σ',a,-,c⟩ := part_move (n:=n) E ∅ (disjoint_empty_right _) n (n+stair n)
  rw [hits_part,c]
  have : (part n r' σ' ∅ (∅ ∪ E)).card ≤ (fam r' σ').card := card_le_card (filter_subset _ _)
  refine (Nat.cast_le.mpr this).trans ((h r' σ').trans_eq ?_)
  rw [a,en_beads,q_prod]
  congr 3
  ring

theorem size_bound {d S n r m e : ℝ} (rn : r-n = d ∨ r-n = -d) (a : m+d^2/2 = n-S)
    (h : e/2 ≤ S) (de : d ≤ e) (h1 : d = 0 ∨ 1 ≤ d) : m ≤ r := by
  rcases h1 with h1|h1
  · subst h1
    rcases rn with h|h <;> linarith
  · have : d ≤ d^2 := by nlinarith
    rcases rn with h|h <;> linarith

theorem hits_lower : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ E : Finset ℕ,
    (E.card:ℝ)^2/2 + ∑ i ∈ E, |site n i| ≤ n →
    ∃ m d : ℕ, d ≤ E.card^2 ∧ (m:ℝ) = n - ∑ i ∈ E, |site n i| - d/2 ∧
      (hits n E : ℝ) ≤ p m ∧
      (p m:ℝ) ≤ hits n E + C*(∏ i ∈ E, q n i)*(∑ i ∈ E, q n i)*p n := by
  obtain ⟨C,hC,h⟩ := fam_upper
  refine ⟨C,hC,h.mono fun n h E hE => ?_⟩
  obtain ⟨r',σ',a,b,c⟩ := part_move (n:=n) E ∅ (disjoint_empty_right _) n (n+stair n)
  rw [hits_part,c,empty_union]
  rw [en_beads,sub_self,zero_pow two_ne_zero,zero_div,add_zero] at a
  have hs (i : ℕ) : 1/2 ≤ |site n i| := by
    rw [← turn_site]
    unfold turn site
    split_ifs with h
    · have : (n:ℝ) ≤ i := by exact_mod_cast h
      push_cast; linarith
    · have : (i:ℝ)+1 ≤ n := by exact_mod_cast (not_le.mp h)
      push_cast; linarith
  have hE' : (E.card:ℝ)/2 ≤ ∑ i ∈ E, |site n i| := by
    have := card_nsmul_le_sum E _ _ fun i _ => hs i
    rw [nsmul_eq_mul] at this; linarith
  set d := (r'-n).natAbs with hd
  have dE : d ≤ E.card := by
    have := abs_le.mp b
    omega
  have dr : (d:ℝ)^2 = ((r':ℝ)-n)^2 := by
    have : ((d:ℤ))^2 = (r'-n)^2 := Int.natAbs_sq _
    exact_mod_cast this
  have dle : (d:ℝ) ≤ E.card := by exact_mod_cast dE
  have d2 : (d:ℝ)^2 ≤ (E.card:ℝ)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) dle 2
  have rn : (r':ℝ)-n = d ∨ (r':ℝ)-n = -d := sq_eq_sq_iff_eq_or_eq_neg.mp dr.symm
  have cn : (E.card:ℝ) ≤ n := by
    rcases Nat.eq_zero_or_pos E.card with e|e
    · rw [e]; push_cast; exact Nat.cast_nonneg _
    · have : (1:ℝ) ≤ E.card := by exact_mod_cast e
      nlinarith
  have r0 : 0 ≤ r' := by
    have : (0:ℝ) ≤ r' := by rcases rn with h|h <;> linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)]
    exact_mod_cast this
  obtain ⟨r,rfl⟩ := Int.eq_ofNat_of_zero_le r0
  have low : (stair r:ℝ) ≤ σ' := by
    unfold en at a
    rw [stair_cast]
    push_cast at a dr ⊢
    nlinarith
  obtain ⟨m,hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ σ'-stair r by
    have : (stair r:ℤ) ≤ σ' := by exact_mod_cast low
    omega)
  obtain rfl : σ' = m+stair r := by omega
  rw [en_beads] at a
  push_cast at dr rn
  rw [← dr] at a
  have mr : m ≤ r := by
    have : (m:ℝ) ≤ r := size_bound rn a hE' dle ((Nat.eq_zero_or_pos d).imp
      (fun e => by exact_mod_cast e) fun e => by exact_mod_cast e)
    exact_mod_cast this
  refine ⟨m,d^2,Nat.pow_le_pow_left dE 2,by push_cast; linarith,?_,?_⟩
  · rw [← beads_count mr,← fam_beads]
    exact_mod_cast card_le_card (filter_subset _ _)
  · rw [← beads_count mr,← fam_beads]
    have sub : fam r (m+stair r) ⊆ part n r (m+stair r) ∅ E ∪
        E.biUnion fun i => part n r (m+stair r) {i} ∅ := by
      intro D hD
      by_cases e : ∃ i ∈ E, exc n i D
      · obtain ⟨i,hi,x⟩ := e
        refine mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hD,?_,by simp⟩⟩)
        intro j hj; rw [mem_singleton.mp hj]; exact x
      · refine mem_union_left _ (mem_filter.mpr ⟨hD,by simp,fun i hi x => e ⟨i,hi,x⟩⟩)
    have one (i : ℕ) : ((part n r (m+stair r) {i} ∅).card : ℝ) ≤
        C*(∏ j ∈ E, q n j)*q n i*p n := by
      have := part_flip (n:=n) (r:=r) (σ:=m+stair r) (i:=i) (E:=∅) (P:=∅) (not_mem_empty _)
        (not_mem_empty _)
      rw [insert_emptyc_eq] at this
      rw [this]
      refine (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans ((h _ _).trans ?_)
      rw [en_flip,en_beads,← dr,a,q_prod]
      unfold q
      apply le_of_eq
      have x : exp (rate n*((n:ℝ) - ∑ i ∈ E, |site n i| - |site n i| - n)) =
          exp (-(rate n*∑ i ∈ E, |site n i|))*exp (-(rate n*|site n i|)) := by
        rw [← exp_add]; congr 1; ring
      rw [x]; ring
    have t : ((fam r (m+stair r)).card : ℝ) ≤ (part n r (m+stair r) ∅ E).card +
        ∑ i ∈ E, ((part n r (m+stair r) {i} ∅).card : ℝ) := by
      exact_mod_cast (card_le_card sub).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left card_biUnion_le _))
    refine t.trans (add_le_add_left ((sum_le_sum fun i _ => one i).trans_eq ?_) _)
    rw [← sum_mul,← mul_sum]

end SignLaws.Long
