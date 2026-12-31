import SignLaws.LongMain

/-!
# Leading places in the window

The sums over the bead sets with a leading place are sums of products over the window.
-/
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace SignLaws.Long

/-- The conditions on the parameters for one `n`. -/
structure Fit (n k E : ℕ) (T' T : ℝ) : Prop where
  npos : 0 < n
  kpos : 0 < k
  Epos : 0 < E
  Ek : E < k
  room : lo n T + k ≤ lo n T'
  low : 0 ≤ lo n T
  top : hi n ≤ n
  sub : T' ≤ T

variable {n k E : ℕ} {T' T : ℝ}

/-- The weights that detect a leading place. -/
def c1 (n k E i j : ℕ) : ℝ := if dst n i < dst n j + E ∨ j = mate n k i then 1 else 0

/-- The weights that also give the sign. -/
def c2 (n k E i j : ℕ) : ℝ :=
  if dst n i < dst n j + E ∨ j = mate n k i then 1 else if j ∈ inside n k i then 2 else 0

theorem c1_range (n k E i j : ℕ) : 0 ≤ c1 n k E i j ∧ c1 n k E i j ≤ 2 := by
  unfold c1; split_ifs <;> norm_num
theorem c2_range (n k E i j : ℕ) : 0 ≤ c2 n k E i j ∧ c2 n k E i j ≤ 2 := by
  unfold c2; split_ifs <;> norm_num

/-- Leading among the places of the window. -/
def LeadW (n k E : ℕ) (T : ℝ) (i : ℕ) (B : Finset ℕ) : Prop :=
  exc n i B ∧ ∀ j ∈ win n T \ {i}, exc n j B → dst n j + E ≤ dst n i ∧ j ≠ mate n k i

theorem inside_dst (f : Fit n k E T' T) {i j : ℕ} (hi' : i ∈ win n T') (hj : j ∈ inside n k i) :
    dst n i - k < dst n j ∧ dst n j < dst n i ∧ j < 2*n := by
  obtain ⟨a,b,c⟩ := (mem_win f.npos).mp hi'
  have := f.room
  have := f.low
  unfold inside at hj
  unfold dst at *
  by_cases t : n ≤ i
  · rw [if_pos t] at *
    rw [mem_Ioo] at hj
    rw [if_pos (by omega)]; omega
  · rw [if_neg t] at *
    rw [mem_Ioo] at hj
    rw [if_neg (by omega)]; omega

theorem inside_win (f : Fit n k E T' T) {i : ℕ} (hi' : i ∈ win n T') :
    inside n k i ⊆ win n T \ {i} := by
  intro j hj
  obtain ⟨a,b,c⟩ := inside_dst f hi' hj
  obtain ⟨-,d,e⟩ := (mem_win f.npos).mp hi'
  have := f.room
  rw [mem_sdiff,mem_win f.npos,mem_singleton]
  refine ⟨by omega,?_⟩
  rintro rfl; omega

theorem mate_dst (f : Fit n k E T' T) {i : ℕ} (hi' : i ∈ win n T') :
    dst n (mate n k i) = dst n i - k ∧ mate n k i < 2*n := by
  obtain ⟨a,b,c⟩ := (mem_win f.npos).mp hi'
  have := f.room
  have := f.low
  unfold mate dst at *
  by_cases t : n ≤ i
  · rw [if_pos t] at *
    rw [if_pos (by omega)]; omega
  · rw [if_neg t] at *
    rw [if_neg (by omega)]; omega

theorem mate_win (f : Fit n k E T' T) {i : ℕ} (hi' : i ∈ win n T') :
    mate n k i ∈ win n T \ {i} := by
  obtain ⟨a,b⟩ := mate_dst f hi'
  obtain ⟨-,d,e⟩ := (mem_win f.npos).mp hi'
  have := f.room
  have := f.kpos
  rw [mem_sdiff,mem_win f.npos,mem_singleton]
  refine ⟨by omega,fun e => ?_⟩
  rw [e] at a; omega

/-- The product for one bead set. -/
def pr (n : ℕ) (T : ℝ) (c : ℕ → ℕ → ℝ) (i : ℕ) (B : Finset ℕ) : ℝ :=
  if exc n i B then ∏ j ∈ win n T \ {i}, (1 + if exc n j B then -c i j else 0) else 0

theorem not_lead {i : ℕ} {B : Finset ℕ} (h : exc n i B) (l : ¬ LeadW n k E T i B) :
    ∃ j ∈ win n T \ {i}, exc n j B ∧ (dst n i < dst n j + E ∨ j = mate n k i) := by
  by_contra! w
  exact l ⟨h,fun j hj e => w j hj e⟩

theorem pr_one (n k E : ℕ) (T : ℝ) (i : ℕ) (B : Finset ℕ) :
    pr n T (c1 n k E) i B = if LeadW n k E T i B then 1 else 0 := by
  unfold pr LeadW
  by_cases h : exc n i B
  swap
  · rw [if_neg h,if_neg (fun x => h x.1)]
  rw [if_pos h]
  split_ifs with l
  · refine prod_eq_one fun j hj => ?_
    split_ifs with e
    · have := l.2 j hj e
      unfold c1
      rw [if_neg (by push_neg; exact this)]; ring
    · ring
  · obtain ⟨j,hj,e,w⟩ := not_lead h l
    refine prod_eq_zero hj ?_
    unfold c1
    rw [if_pos e,if_pos w]; ring

theorem pr_two (f : Fit n k E T' T) {i : ℕ} (hi' : i ∈ win n T') (B : Finset ℕ) :
    pr n T (c2 n k E) i B = if LeadW n k E T i B then
      (-1)^((inside n k i).filter fun j => exc n j B).card else 0 := by
  unfold pr
  by_cases h : exc n i B
  swap
  · rw [if_neg h,if_neg (fun x => h x.1)]
  rw [if_pos h]
  split_ifs with l
  · symm
    rw [← prod_const,prod_filter]
    refine (prod_congr rfl fun j hj => ?_).trans (prod_subset (inside_win f hi') fun j hj hn => ?_)
    · split_ifs with e
      · have := l.2 j (inside_win f hi' hj) e
        unfold c2
        rw [if_neg (by push_neg; exact this),if_pos hj]; norm_num
      · ring
    · split_ifs with e
      · have := l.2 j hj e
        unfold c2
        rw [if_neg (by push_neg; exact this),if_neg hn]; ring
      · ring
  · obtain ⟨j,hj,e,w⟩ := not_lead h l
    refine prod_eq_zero hj ?_
    unfold c2
    rw [if_pos e,if_pos w]; ring

theorem lead_unique (f : Fit n k E T' T) {i j : ℕ} (hi' : i ∈ win n T') (hj : j ∈ win n T')
    {B : Finset ℕ} (h : LeadW n k E T i B) (h' : LeadW n k E T j B) : i = j := by
  by_contra ne
  have a := h.2 j (mem_sdiff.mpr ⟨win_mono f.sub hj,by rw [mem_singleton]; exact Ne.symm ne⟩) h'.1
  have b := h'.2 i (mem_sdiff.mpr ⟨win_mono f.sub hi',by rw [mem_singleton]; exact ne⟩) h.1
  have := f.Epos
  omega

theorem pr_sum (c : ℕ → ℕ → ℝ) (i : ℕ) :
    ∑ B ∈ beads n n, pr n T c i B = wsum n T {i} (fun j => -c i j) := by
  unfold pr wsum
  rw [sum_filter]
  refine sum_congr rfl fun B _ => ?_
  simp only [mem_singleton,forall_eq]

/-- The exponents. -/
theorem weight_sum (f : Fit n k E T' T) {i : ℕ} (hi' : i ∈ win n T') (c : ℕ → ℕ → ℝ) (u : ℤ)
    (hu : lo n T ≤ u) (hu' : u ≤ dst n i)
    (hc : ∀ m : ℤ, lo n T ≤ m → m < hi n →
      (if n+m.toNat = i then 0 else c i (n+m.toNat)) +
      (if n-1-m.toNat = i then 0 else c i (n-1-m.toNat)) =
        (if u ≤ m then 2 else 0) - (if m = dst n i then 1 else 0) +
          if m = dst n i - k then 1 else 0) :
    ∑ j ∈ win n T \ {i}, c i j*q n j =
      2*(Y (rate n) u - Y (rate n) (hi n)) - qd (rate n) (dst n i) + qd (rate n) (dst n i - k) := by
  have r := rate_pos f.npos
  obtain ⟨-,d,e⟩ := (mem_win f.npos).mp hi'
  have := f.room
  have lw := f.low
  have tp := f.top
  have a : ∑ j ∈ win n T \ {i}, c i j*q n j = ∑ j ∈ win n T, (if j = i then 0 else c i j)*q n j := by
    rw [sdiff_singleton_eq_erase,← add_sum_erase (win n T) _ (win_mono f.sub hi')]
    rw [if_pos rfl,zero_mul,zero_add]
    exact sum_congr rfl fun j hj => by rw [if_neg (ne_of_mem_erase hj)]
  rw [a,sum_win f.npos f.low f.top]
  have b : ∀ m ∈ Ico (lo n T) (hi n),
      (if n+m.toNat = i then 0 else c i (n+m.toNat))*q n (n+m.toNat) +
      (if n-1-m.toNat = i then 0 else c i (n-1-m.toNat))*q n (n-1-m.toNat) =
      2*(if u ≤ m then qd (rate n) m else 0) - (if m = dst n i then qd (rate n) m else 0) +
        (if m = dst n i - k then qd (rate n) m else 0) := by
    intro m hm
    rw [mem_Ico] at hm
    rw [q_dst,q_dst,dst_up n (by omega),dst_down n (by omega) (by omega),← add_mul,
      hc m hm.1 hm.2]
    split_ifs <;> ring
  rw [sum_congr rfl b,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_ite_eq',sum_ite_eq',
    if_pos (mem_Ico.mpr (by omega)),if_pos (mem_Ico.mpr (by omega)),← sum_filter]
  have : (Ico (lo n T) (hi n)).filter (fun m => u ≤ m) = Ico u (hi n) := by
    ext m; simp only [mem_filter,mem_Ico]; omega
  rw [this,qd_sum r (by omega)]

theorem weight_one (f : Fit n k E T' T) {i : ℕ} (hi' : i ∈ win n T') :
    ∑ j ∈ win n T \ {i}, c1 n k E i j*q n j =
      2*(Y (rate n) (dst n i - (E-1:ℤ)) - Y (rate n) (hi n)) - qd (rate n) (dst n i)
        + qd (rate n) (dst n i - k) := by
  obtain ⟨i2,d,e⟩ := (mem_win f.npos).mp hi'
  have := f.room
  have lw := f.low
  have tp := f.top
  have := f.Ek
  have := f.Epos
  refine weight_sum f hi' _ _ (by omega) (by omega) fun m h1 h2 => ?_
  unfold c1 mate
  rw [dst_up n (by omega),dst_down n (by omega) (by omega)]
  generalize hdd : dst n i = D at *
  unfold dst at hdd
  by_cases t : n ≤ i
  · simp only [if_pos t] at hdd ⊢
    split_ifs <;> first | omega | norm_num
  · simp only [if_neg t] at hdd ⊢
    split_ifs <;> first | omega | norm_num

theorem weight_two (f : Fit n k E T' T) {i : ℕ} (hi' : i ∈ win n T') :
    ∑ j ∈ win n T \ {i}, c2 n k E i j*q n j =
      2*(Y (rate n) (dst n i - (k-1:ℤ)) - Y (rate n) (hi n)) - qd (rate n) (dst n i)
        + qd (rate n) (dst n i - k) := by
  obtain ⟨i2,d,e⟩ := (mem_win f.npos).mp hi'
  have := f.room
  have lw := f.low
  have tp := f.top
  have := f.Ek
  have := f.Epos
  refine weight_sum f hi' _ _ (by omega) (by omega) fun m h1 h2 => ?_
  unfold c2 mate inside
  rw [dst_up n (by omega),dst_down n (by omega) (by omega)]
  generalize hdd : dst n i = D at *
  unfold dst at hdd
  by_cases t : n ≤ i
  · simp only [if_pos t,mem_Ioo] at hdd ⊢
    split_ifs <;> first | omega | norm_num
  · simp only [if_neg t,mem_Ioo] at hdd ⊢
    split_ifs <;> first | omega | norm_num

end SignLaws.Long
