import SignLaws.LongCount

/-!
# The number of hooks of a given length

Moving beads down by `k` places is a bijection. It gives the factorial moments of the number of
the hooks of length `k` in a random partition, and from them the probability that there is none.
-/
noncomputable section
open Finset Real Filter Topology
open scoped Classical Nat
namespace SignLaws.Long
open OPAC038 OPAC038.Singletons

/-- The beads that can be moved down by `k`. -/
def rem (k : ℕ) (B : Finset ℕ) : Finset ℕ := B.filter fun x => k ≤ x ∧ x-k ∉ B
/-- The beads that can be moved up by `k`. -/
def add (k : ℕ) (B : Finset ℕ) : Finset ℕ := B.filter fun y => y+k ∉ B

def dn (k : ℕ) (J : Finset ℕ) : Finset ℕ := J.image fun x => x-k
def upk (k : ℕ) (J : Finset ℕ) : Finset ℕ := J.image fun y => y+k

theorem mem_dn {k : ℕ} {B J : Finset ℕ} (h : J ⊆ rem k B) (y : ℕ) : y ∈ dn k J ↔ y+k ∈ J := by
  unfold dn
  rw [mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    have := (mem_filter.mp (h hx)).2.1
    rwa [Nat.sub_add_cancel this]
  · intro hy; exact ⟨_,hy,Nat.add_sub_cancel _ _⟩

theorem mem_upk (k : ℕ) (J : Finset ℕ) (x : ℕ) : x ∈ upk k J ↔ k ≤ x ∧ x-k ∈ J := by
  unfold upk
  rw [mem_image]
  constructor
  · rintro ⟨y,hy,rfl⟩; exact ⟨Nat.le_add_left _ _,by rwa [Nat.add_sub_cancel]⟩
  · rintro ⟨a,b⟩; exact ⟨_,b,Nat.sub_add_cancel a⟩

def moveDn (k : ℕ) (B J : Finset ℕ) : Finset ℕ := (B \ J) ∪ dn k J
def moveUp (k : ℕ) (B J : Finset ℕ) : Finset ℕ := (B \ J) ∪ upk k J

theorem dn_facts {k : ℕ} (hk : 0 < k) {B J : Finset ℕ} (h : J ⊆ rem k B) :
    dn k J ⊆ add k (moveDn k B J) ∧ moveUp k (moveDn k B J) (dn k J) = B ∧ upk k (dn k J) = J := by
  have r (x : ℕ) (hx : x ∈ J) := mem_filter.mp (h hx)
  have e : upk k (dn k J) = J := by
    ext x
    rw [mem_upk,mem_dn h]
    constructor
    · rintro ⟨a,b⟩; rwa [Nat.sub_add_cancel a] at b
    · intro hx; have := (r x hx).2.1; exact ⟨this,by rwa [Nat.sub_add_cancel this]⟩
  refine ⟨fun y hy => ?_,?_,e⟩
  · have hy' := (mem_dn h y).mp hy
    refine mem_filter.mpr ⟨mem_union_right _ hy,fun x => ?_⟩
    rcases mem_union.mp x with x|x
    · exact (mem_sdiff.mp x).2 hy'
    · have := (r _ ((mem_dn h _).mp x)).2.2
      rw [Nat.add_sub_cancel] at this
      exact this (r _ hy').1
  · unfold moveUp
    rw [e]
    unfold moveDn
    ext x
    rw [mem_union,mem_sdiff,mem_union,mem_sdiff]
    constructor
    · rintro (⟨a|a,b⟩|a)
      · exact a.1
      · exact absurd a b
      · exact (r x a).1
    · intro hx
      by_cases j : x ∈ J
      · exact Or.inr j
      · refine Or.inl ⟨Or.inl ⟨hx,j⟩,fun d => ?_⟩
        have := (r _ ((mem_dn h x).mp d)).2.2
        rw [Nat.add_sub_cancel] at this
        exact this hx

theorem up_facts {k : ℕ} (hk : 0 < k) {B J : Finset ℕ} (h : J ⊆ add k B) :
    upk k J ⊆ rem k (moveUp k B J) ∧ moveDn k (moveUp k B J) (upk k J) = B ∧
      dn k (upk k J) = J := by
  have r (x : ℕ) (hx : x ∈ J) := mem_filter.mp (h hx)
  have e : dn k (upk k J) = J := by
    ext x
    unfold dn upk
    simp only [mem_image]
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩; rwa [Nat.add_sub_cancel]
    · intro hx; exact ⟨x+k,⟨x,hx,rfl⟩,Nat.add_sub_cancel _ _⟩
  refine ⟨fun x hx => ?_,?_,e⟩
  · obtain ⟨a,b⟩ := (mem_upk k J x).mp hx
    refine mem_filter.mpr ⟨mem_union_right _ hx,a,fun y => ?_⟩
    rcases mem_union.mp y with y|y
    · exact (mem_sdiff.mp y).2 b
    · obtain ⟨c,d⟩ := (mem_upk k J _).mp y
      have := (r _ d).2
      rw [Nat.sub_add_cancel c] at this
      exact this (r _ b).1
  · unfold moveDn
    rw [e]
    unfold moveUp
    ext x
    rw [mem_union,mem_sdiff,mem_union,mem_sdiff]
    constructor
    · rintro (⟨a|a,b⟩|a)
      · exact a.1
      · exact absurd a b
      · exact (r x a).1
    · intro hx
      by_cases j : x ∈ J
      · exact Or.inr j
      · refine Or.inl ⟨Or.inl ⟨hx,j⟩,fun d => ?_⟩
        obtain ⟨c,d⟩ := (mem_upk k J x).mp d
        have := (r _ d).2
        rw [Nat.sub_add_cancel c] at this
        exact this hx

theorem dn_sum {k : ℕ} {B J : Finset ℕ} (h : J ⊆ rem k B) :
    (moveDn k B J).card = B.card ∧ ∑ x ∈ moveDn k B J, x + k*J.card = ∑ x ∈ B, x := by
  have r (x : ℕ) (hx : x ∈ J) := mem_filter.mp (h hx)
  have JB : J ⊆ B := fun x hx => (r x hx).1
  have inj : Set.InjOn (fun x => x-k) (J : Set ℕ) := by
    intro a ha b hb e
    have := (r a ha).2.1; have := (r b hb).2.1
    dsimp only at e; omega
  have dis : Disjoint (B \ J) (dn k J) := by
    rw [disjoint_left]
    intro y hy hd
    have := (r _ ((mem_dn h y).mp hd)).2.2
    rw [Nat.add_sub_cancel] at this
    exact this (mem_sdiff.mp hy).1
  constructor
  · unfold moveDn
    rw [card_union_of_disjoint dis,dn,card_image_of_injOn inj,card_sdiff_add_card_eq_card JB]
  · unfold moveDn
    rw [sum_union dis,dn,sum_image inj,add_assoc,← sum_sdiff JB]
    congr 1
    rw [card_eq_sum_ones,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have := (r x hx).2.1
    omega

theorem up_sum' {k : ℕ} {B J : Finset ℕ} (h : J ⊆ add k B) :
    (moveUp k B J).card = B.card ∧ ∑ x ∈ moveUp k B J, x = ∑ x ∈ B, x + k*J.card := by
  have r (x : ℕ) (hx : x ∈ J) := mem_filter.mp (h hx)
  have JB : J ⊆ B := fun x hx => (r x hx).1
  have inj : Set.InjOn (fun x => x+k) (J : Set ℕ) := fun a _ b _ e => by dsimp only at e; omega
  have dis : Disjoint (B \ J) (upk k J) := by
    rw [disjoint_left]
    intro y hy hd
    obtain ⟨c,d⟩ := (mem_upk k J y).mp hd
    have := (r _ d).2
    rw [Nat.sub_add_cancel c] at this
    exact this (mem_sdiff.mp hy).1
  constructor
  · unfold moveUp
    rw [card_union_of_disjoint dis,upk,card_image_of_injOn inj,card_sdiff_add_card_eq_card JB]
  · unfold moveUp
    rw [sum_union dis,upk,sum_image inj,← sum_sdiff JB,sum_add_distrib,sum_const,smul_eq_mul]
    ring

/-- Moving `j` beads. -/
theorem moments {n k j : ℕ} (hk : 0 < k) (hj : j*k ≤ n) (P : Finset ℕ → Prop) :
    ∑ B ∈ beads n n, ((powersetCard j (rem k B)).filter P).card =
      ∑ B ∈ beads n (n-j*k), ((powersetCard j (add k B)).filter fun J => P (upk k J)).card := by
  rw [← card_sigma,← card_sigma]
  refine card_bij' (fun x _ => ⟨moveDn k x.1 x.2,dn k x.2⟩) (fun x _ => ⟨moveUp k x.1 x.2,upk k x.2⟩)
    ?_ ?_ ?_ ?_
  · rintro ⟨B,J⟩ h
    simp only [mem_sigma,mem_filter,mem_powersetCard] at h ⊢
    obtain ⟨hB,⟨hJ,cJ⟩,hP⟩ := h
    obtain ⟨a,b,c⟩ := dn_facts hk hJ
    obtain ⟨d,e⟩ := dn_sum hJ
    obtain ⟨f,g⟩ := mem_beads.mp hB
    have cd : (dn k J).card = J.card := by
      conv_rhs => rw [← c]
      unfold upk
      rw [card_image_of_injective _ (add_left_injective k)]
    refine ⟨mem_beads.mpr ⟨d.trans f,?_⟩,⟨a,cd.trans cJ⟩,by rwa [c]⟩
    rw [g,cJ,Nat.mul_comm k j] at e; omega
  · rintro ⟨B,J⟩ h
    simp only [mem_sigma,mem_filter,mem_powersetCard] at h ⊢
    obtain ⟨hB,⟨hJ,cJ⟩,hP⟩ := h
    obtain ⟨a,b,c⟩ := up_facts hk hJ
    obtain ⟨d,e⟩ := up_sum' hJ
    obtain ⟨f,g⟩ := mem_beads.mp hB
    refine ⟨mem_beads.mpr ⟨d.trans f,?_⟩,⟨a,?_⟩,hP⟩
    · rw [g,cJ,Nat.mul_comm k j] at e; omega
    · unfold upk; rw [card_image_of_injective _ (add_left_injective k),cJ]
  · rintro ⟨B,J⟩ h
    simp only [mem_sigma,mem_filter,mem_powersetCard] at h
    obtain ⟨a,b,c⟩ := dn_facts hk h.2.1.1
    simp only [b,c]
  · rintro ⟨B,J⟩ h
    simp only [mem_sigma,mem_filter,mem_powersetCard] at h
    obtain ⟨a,b,c⟩ := up_facts hk h.2.1.1
    simp only [b,c]

theorem low_full {r m h : ℕ} {B : Finset ℕ} (hB : B ∈ beads r m) (hh : h+m < r) : h ∈ B := by
  by_contra x
  obtain ⟨c,s⟩ := mem_beads.mp hB
  have := stair_le (insert h B)
  rw [card_insert_of_not_mem x,sum_insert x,c,s,stair_succ] at this
  omega

theorem rem_bound {r m k : ℕ} {B : Finset ℕ} (hB : B ∈ beads r m) : k*(rem k B).card ≤ m := by
  obtain ⟨c,s⟩ := mem_beads.mp hB
  obtain ⟨a,b⟩ := dn_sum (subset_refl (rem k B))
  have := stair_le (moveDn k B (rem k B))
  rw [a,c] at this
  omega

/-- There are `k` more ways to move a bead up than down. -/
theorem add_rem {k : ℕ} (hk : 0 < k) (B : Finset ℕ) (low : range k ⊆ B) :
    (add k B).card = k + (rem k B).card := by
  -- both sides count the beads without a neighbour, up to the beads below k
  have a := filter_card_add_filter_neg_card_eq_card (s:=B) (fun y => y+k ∉ B)
  have b := filter_card_add_filter_neg_card_eq_card (s:=B) (fun x => k ≤ x ∧ x-k ∉ B)
  have c : (B.filter fun x => ¬ (k ≤ x ∧ x-k ∉ B)).card =
      k + (B.filter fun y => ¬ y+k ∉ B).card := by
    have : B.filter (fun x => ¬ (k ≤ x ∧ x-k ∉ B)) =
        range k ∪ (B.filter fun y => ¬ y+k ∉ B).image (fun y => y+k) := by
      ext x
      simp only [mem_filter,mem_union,mem_range,mem_image,not_not,not_and]
      constructor
      · rintro ⟨u,v⟩
        by_cases w : k ≤ x
        · exact Or.inr ⟨x-k,⟨v w,by rwa [Nat.sub_add_cancel w]⟩,Nat.sub_add_cancel w⟩
        · exact Or.inl (not_le.mp w)
      · rintro (u|⟨y,⟨v,w⟩,rfl⟩)
        · exact ⟨low (mem_range.mpr u),fun w => absurd w (not_le.mpr u)⟩
        · exact ⟨w,fun _ => by rwa [Nat.add_sub_cancel]⟩
    rw [this,card_union_of_disjoint,card_range,card_image_of_injective _ (add_left_injective k)]
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨y,-,rfl⟩ := mem_image.mp hy
    rw [mem_range] at hx; omega
  unfold add rem
  omega

/-- The factorial moments. -/
theorem choose_moment {n k j : ℕ} (hk : 0 < k) (hj1 : 1 ≤ j) (hj : j*k ≤ n) :
    ∑ B ∈ beads n n, (rem k B).card.choose j =
      ∑ B ∈ beads n (n-j*k), (k+(rem k B).card).choose j := by
  have m := moments hk hj (fun _ => True)
  simp only [Finset.filter_True,card_powersetCard] at m
  rw [m]
  refine sum_congr rfl fun B hB => ?_
  rw [add_rem hk B fun h hh => low_full hB ?_]
  have := mem_range.mp hh
  have : k ≤ j*k := Nat.le_mul_of_pos_left _ hj1
  omega

theorem partial_alt (M J : ℕ) :
    ∑ j ∈ range (J+1), (-1:ℝ)^j*((M+1).choose j) = (-1)^J*(M.choose J) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ,ih,Nat.choose_succ_succ]
    push_cast; ring

theorem bonferroni (N J : ℕ) :
    |(if N = 0 then (1:ℝ) else 0) - ∑ j ∈ range (J+1), (-1:ℝ)^j*(N.choose j)| ≤ N.choose (J+1) := by
  cases N with
  | zero =>
    have : ∑ j ∈ range (J+1), (-1:ℝ)^j*((Nat.choose 0 j : ℕ):ℝ) = 1 := by
      rw [sum_range_succ']
      simp
    rw [this]; simp
  | succ M =>
    rw [partial_alt,if_neg (Nat.succ_ne_zero _),zero_sub,abs_neg,abs_mul,abs_pow,abs_neg,abs_one,
      one_pow,one_mul,abs_of_nonneg (Nat.cast_nonneg _),Nat.choose_succ_succ]
    push_cast
    linarith [(Nat.cast_nonneg (M.choose (J+1)) : (0:ℝ) ≤ _)]

end SignLaws.Long
