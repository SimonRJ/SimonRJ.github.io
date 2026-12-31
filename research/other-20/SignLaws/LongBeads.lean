import SignLaws.LongCoefficient
import SignLaws.ColouredGap

/-!
# Sets of beads

A partition of `m` with at most `r` parts is the same as a set of `r` natural numbers with
the sum `m + (0 + 1 + … + (r-1))`. For `r ≥ m` the number of these sets is the number of
partitions of `m`.
-/
noncomputable section
open Finset
open scoped Classical
namespace SignLaws.Long
open OPAC038 OPAC038.Singletons OPAC038.CycleWeights

/-- The sum of the numbers below `r`. -/
def stair (r : ℕ) : ℕ := ∑ i ∈ range r, i

theorem stair_succ (r : ℕ) : stair (r+1) = stair r + r := sum_range_succ _ _

/-- The sets of `r` beads that belong to the partitions of `m`. -/
def beads (r m : ℕ) : Finset (Finset ℕ) :=
  ((range (r+m)).powersetCard r).filter fun B => ∑ i ∈ B, i = m + stair r

theorem stair_le (B : Finset ℕ) : stair B.card ≤ ∑ i ∈ B, i := by
  induction B using Finset.induction_on_max with
  | h0 => simp [stair]
  | step a B h ih =>
    have na : a ∉ B := fun k => lt_irrefl _ (h a k)
    rw [card_insert_of_not_mem na,stair_succ,sum_insert na]
    have : B.card ≤ a := by
      have := card_le_card (fun x hx => mem_range.mpr (h x hx) : B ⊆ range a)
      rwa [card_range] at this
    omega

theorem mem_beads {r m : ℕ} {B : Finset ℕ} :
    B ∈ beads r m ↔ B.card = r ∧ ∑ i ∈ B, i = m + stair r := by
  unfold beads
  rw [mem_filter,mem_powersetCard]
  refine ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fun b hb => ?_,h.1⟩,h.2⟩⟩
  have a := stair_le (B.erase b)
  have c := add_sum_erase B (fun i => i) hb
  have d := card_erase_add_one hb
  dsimp only at c
  rw [h.2,← h.1,← d,stair_succ] at c
  rw [mem_range]
  omega

/-- The cycle profiles of size `m` with lengths at most `r`. -/
def short (r m : ℕ) := (rows m).filter fun f => ∀ k, r < k → f k = 0

theorem short_all {r m : ℕ} (h : m ≤ r) : (short r m).card = p m := by
  have : short r m = rows m := filter_true_of_mem fun f hf k hk =>
    (CycleWeights.mem.mp hf).2.1 k (by omega)
  rw [this,rows,List.toFinset_card_of_nodup (columns_nd m)]
  rfl

theorem add_injective (k : ℕ) : Function.Injective (CycleWeights.add k) := by
  intro f g eq
  funext i
  have := congrFun eq i
  by_cases h : i = k <;> simpa [CycleWeights.add,put,h] using this

theorem short_succ (r m : ℕ) : (short (r+1) m).card =
    (short r m).card + if r+1 ≤ m then (short (r+1) (m-(r+1))).card else 0 := by
  have a := filter_card_add_filter_neg_card_eq_card (s:=short (r+1) m) (fun f => f (r+1) = 0)
  rw [← a]
  congr 1
  · congr 1
    ext f
    simp only [short,mem_filter]
    constructor
    · rintro ⟨⟨h,u⟩,z⟩
      refine ⟨h,fun k hk => ?_⟩
      by_cases e : k = r+1
      · rw [e,z]
      · exact u k (by omega)
    · rintro ⟨h,u⟩
      exact ⟨⟨h,fun k hk => u k (by omega)⟩,u _ (by omega)⟩
  · split_ifs with hm
    · rw [← card_image_of_injective (short (r+1) (m-(r+1))) (add_injective (r+1))]
      congr 1
      have i := inserted (n:=m) (k:=r+1) (by omega) hm
      ext f
      have j := Finset.ext_iff.mp i f
      simp only [short,mem_filter,mem_image] at j ⊢
      constructor
      · rintro ⟨⟨h,u⟩,z⟩
        obtain ⟨g,hg,rfl⟩ := j.mp ⟨h,Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero z)⟩
        refine ⟨g,⟨hg,fun k hk => ?_⟩,rfl⟩
        have := u k hk
        rwa [CycleWeights.add,put,if_neg (by omega)] at this
      · rintro ⟨g,⟨hg,u⟩,rfl⟩
        have := j.mpr ⟨g,hg,rfl⟩
        refine ⟨⟨this.1,fun k hk => ?_⟩,fun z => ?_⟩
        · rw [CycleWeights.add,put,if_neg (by omega)]; exact u k hk
        · rw [CycleWeights.add,put,if_pos rfl] at z; omega
    · rw [card_eq_zero,filter_eq_empty_iff]
      intro f hf
      rw [not_not]
      exact (CycleWeights.mem.mp (mem_filter.mp hf).1).2.1 _ (by omega)

/-- Move all beads up by one place. -/
def up (B : Finset ℕ) : Finset ℕ := B.map ⟨fun i => i+1,fun _ _ h => Nat.succ_injective h⟩

theorem up_card (B : Finset ℕ) : (up B).card = B.card := card_map _
theorem up_sum (B : Finset ℕ) : ∑ i ∈ up B, i = ∑ i ∈ B, i + B.card := by
  rw [up,sum_map]
  simp [sum_add_distrib]
theorem up_zero (B : Finset ℕ) : 0 ∉ up B := by simp [up]
theorem up_injective : Function.Injective up := fun _ _ h => map_injective _ h
theorem up_surj {B : Finset ℕ} (h : 0 ∉ B) : ∃ A, up A = B := by
  refine ⟨B.image Nat.pred,?_⟩
  ext x
  simp only [up,mem_map,mem_image,Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    have : y ≠ 0 := fun e => h (e ▸ hy)
    rwa [Nat.pred_eq_sub_one,Nat.sub_add_cancel (Nat.pos_of_ne_zero this)]
  · intro hx
    have : x ≠ 0 := fun e => h (e ▸ hx)
    exact ⟨x-1,⟨x,hx,rfl⟩,Nat.sub_add_cancel (Nat.pos_of_ne_zero this)⟩

theorem beads_succ (r m : ℕ) : (beads (r+1) m).card =
    (beads r m).card + if r+1 ≤ m then (beads (r+1) (m-(r+1))).card else 0 := by
  have a := filter_card_add_filter_neg_card_eq_card (s:=beads (r+1) m) (fun B => 0 ∈ B)
  rw [← a]
  congr 1
  · have inj : Function.Injective fun B => insert 0 (up B) := by
      intro B C e
      apply up_injective
      have := congrArg (fun D => D.erase 0) e
      simpa [erase_insert (up_zero _)] using this
    rw [← card_image_of_injective (beads r m) inj]
    congr 1
    ext B
    simp only [mem_filter,mem_image,mem_beads]
    constructor
    · rintro ⟨⟨c,s⟩,z⟩
      obtain ⟨A,hA⟩ := up_surj (not_mem_erase 0 B)
      have c' := card_erase_add_one z
      have s' := add_sum_erase B (fun i => i) z
      dsimp only at s'
      rw [← hA,up_card] at c'
      rw [← hA,up_sum] at s'
      refine ⟨A,⟨by omega,?_⟩,by rw [hA,insert_erase z]⟩
      rw [stair_succ] at s
      omega
    · rintro ⟨A,⟨c,s⟩,rfl⟩
      refine ⟨⟨?_,?_⟩,mem_insert_self _ _⟩
      · rw [card_insert_of_not_mem (up_zero _),up_card,c]
      · rw [sum_insert (up_zero _),up_sum,s,c,stair_succ]; ring
  · split_ifs with hm
    · rw [← card_image_of_injective (beads (r+1) (m-(r+1))) up_injective]
      congr 1
      ext B
      simp only [mem_filter,mem_image,mem_beads]
      constructor
      · rintro ⟨⟨c,s⟩,z⟩
        obtain ⟨A,rfl⟩ := up_surj z
        rw [up_card] at c
        rw [up_sum] at s
        exact ⟨A,⟨c,by omega⟩,rfl⟩
      · rintro ⟨A,⟨c,s⟩,rfl⟩
        exact ⟨⟨by rw [up_card,c],by rw [up_sum,s,c]; omega⟩,up_zero _⟩
    · rw [card_eq_zero,filter_eq_empty_iff]
      intro B hB z
      obtain ⟨A,rfl⟩ := up_surj z
      obtain ⟨c,s⟩ := mem_beads.mp hB
      have := stair_le A
      rw [up_card] at c
      rw [up_sum] at s
      rw [c] at this s
      omega

theorem beads_short (r m : ℕ) : (beads r m).card = (short r m).card := by
  induction r generalizing m with
  | zero =>
    rcases Nat.eq_zero_or_pos m with rfl|h
    · rw [short_all le_rfl]
      have : beads 0 0 = {∅} := by
        ext B
        rw [mem_beads,mem_singleton,card_eq_zero]
        exact ⟨fun h => h.1,fun h => by subst h; simp [stair]⟩
      rw [this]; rfl
    · have a : beads 0 m = ∅ := by
        rw [eq_empty_iff_forall_not_mem]
        intro B hB
        obtain ⟨c,s⟩ := mem_beads.mp hB
        rw [card_eq_zero] at c
        subst c
        simp [stair] at s
        omega
      have b : short 0 m = ∅ := by
        rw [eq_empty_iff_forall_not_mem]
        intro f hf
        obtain ⟨h,u⟩ := mem_filter.mp hf
        have h := CycleWeights.mem.mp h
        have z : ∀ k, weight k f = 0 := by
          intro k
          induction k with
          | zero => rfl
          | succ k ih => unfold weight at ih ⊢; rw [total,ih,u _ (Nat.succ_pos k)]; rfl
        have := h.2.2
        rw [z] at this
        omega
      rw [a,b]; rfl
  | succ r ih =>
    induction m using Nat.strong_induction_on with
    | _ m im =>
      rw [beads_succ,short_succ,ih]
      split_ifs with h
      · rw [im _ (by omega)]
      · rfl

/-- The number of the bead sets of the partitions of `m`. -/
theorem beads_count {r m : ℕ} (h : m ≤ r) : (beads r m).card = p m :=
  (beads_short r m).trans (short_all h)

end SignLaws.Long
