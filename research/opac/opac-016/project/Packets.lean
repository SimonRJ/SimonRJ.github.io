import Plan
namespace Transfer
open Finset OPAC016 CauchyProduct
set_option maxHeartbeats 1600000
variable {m : ℕ} {cost : Fin m → ℕ} {M : ℕ} {u : ZSeq} {d : ℤ} {N : ℕ}

theorem pack {α β : Type} [DecidableEq β] {s : Finset α} {t : Finset β}
    (f : α → β) {a : α → ℚ} {b : β → ℚ} (nn : ∀ j, 0 ≤ b j)
    (mem : ∀ i ∈ s, f i ∈ t) (inj : ∀ i ∈ s, ∀ j ∈ s, f i = f j → i=j)
    (bound : ∀ i ∈ s, a i ≤ b (f i)) : ∑ i ∈ s, a i ≤ ∑ j ∈ t, b j := by
  apply (sum_le_sum bound).trans
  rw [← sum_image (show Set.InjOn f ↑s from fun i hi j hj => inj i hi j hj)]
  apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => nn j)
  exact image_subset_iff.mpr mem

theorem Packet.nonneg {h : ℕ} (p : Packet cost h) (x : Selection m) : 0 ≤ p.share x :=
  div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (Nat.cast_nonneg _)

def Route.indexed (r : Route cost d) (P : ∀ j : ℕ, Packet cost (j+3)) (N : ℕ) : Prop :=
  ∀ i ∈ r.idx, (r.step i).k % 2 = 1 →
    3 ≤ (r.step i).k ∧ (r.step i).k - 3 < N ∧
    (P ((r.step i).k - 3)).group = (r.step i).G ∧ (P ((r.step i).k - 3)).copies = 1

theorem Route.blocked (r : Route cost d) (P : ∀ j : ℕ, Packet cost (j+3))
    (h : r.indexed P N) (x : Selection m) :
    r.discard x ≤ ∑ j ∈ range N, (P j).share x := by
  have eq : r.discard x = ∑ i ∈ r.idx.filter (fun i => (r.step i).k % 2 = 1),
      (∑ l ∈ (r.step i).G, (r.step i).blocked x l)/(r.step i).G.card := by
    unfold discard; rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases b : (r.step i).k % 2 = 1 <;> simp [Step.blocked,b]
  rw [eq]
  apply pack (fun i => (r.step i).k-3) (fun j => (P j).nonneg x)
  · intro i hi
    obtain ⟨hi,b⟩ := mem_filter.mp hi
    exact mem_range.mpr (h i hi b).2.1
  · intro i hi j hj z
    obtain ⟨hi,b⟩ := mem_filter.mp hi
    obtain ⟨hj,w⟩ := mem_filter.mp hj
    have t := (h i hi b).1
    have u := (h j hj w).1
    by_contra ne; exact r.disjoint i hi j hj ne (by omega)
  intro i hi
  obtain ⟨hi,b⟩ := mem_filter.mp hi
  obtain ⟨_,_,g,k⟩ := h i hi b
  simp [Packet.share,g,k,Step.blocked,b,Nat.one_le_iff_ne_zero,Nat.pos_iff_ne_zero]

theorem discard_bound (r : Route cost 1) (s : Route cost (-2))
    (P : ∀ j : ℕ, Packet cost (j+3)) (hr : r.indexed P N) (hs : s.indexed P N)
    (x : Selection m) :
    r.discard x + s.discard x ≤ 2*(∑ j ∈ range N, (P j).share x) := by
  rw [two_mul]
  exact add_le_add (r.blocked P hr x) (s.blocked P hs x)

/-- A threshold contribution as a normalized fraction of the source group. -/
def Step.part (s : Step cost) (y : Selection m) (l : ℕ) : ℚ :=
  (∑ k ∈ s.F, if l+1 ≤ y k then (1:ℚ) else 0)/s.G.card

theorem Step.parts (s : Step cost) (y : Selection m) (n : ℤ) (h : valid cost M n y) :
    (∑ k ∈ s.F, s.bonus y k)/s.G.card =
      ∑ l ∈ range M, if s.j % 2 = 1 then 0 else s.part y l := by
  by_cases b : s.j % 2 = 1
  · simp [bonus,b]
  simp only [bonus,part,if_neg b,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro k _
  have cap : y k ≤ M := by
    rw [← h.1]
    exact single_le_sum (fun i _ => Nat.zero_le (y i)) (mem_univ k)
  rw [sum_boole]
  have eq : {l ∈ range M | l+1 ≤ y k} = range (y k) := by ext; simp; omega
  rw [eq,card_range]

def Route.pairs (r : Route cost d) (M : ℕ) : Finset (ℕ × ℕ) :=
  (r.idx ×ˢ range M).filter (fun p => (r.step p.1).j % 2 ≠ 1)

theorem Route.parts (r : Route cost d) (y : Selection m) (n : ℤ) (h : valid cost M n y) :
    r.err y = ∑ p ∈ r.pairs M, (r.step p.1).part y p.2 := by
  unfold err pairs
  rw [sum_filter,sum_product]
  apply sum_congr rfl
  intro i _
  rw [(r.step i).parts y n h]
  apply sum_congr rfl
  intro l _
  by_cases b : (r.step i).j % 2 = 1 <;> simp [b]

theorem Step.part_bound (s : Step cost) (y : Selection m) {h : ℕ} (p : Packet cost h)
    (l : ℕ) (g : p.group = s.F) (t : p.copies = l+1) {B : ℚ}
    (ratio : (s.F.card:ℚ)/s.G.card ≤ B) :
    s.part y l ≤ B*p.share y := by
  apply le_trans _ (mul_le_mul_of_nonneg_right ratio (p.nonneg y))
  unfold part Packet.share
  rw [g,t]
  by_cases b : s.F.card=0
  · simp [card_eq_zero.mp b]
  have bn : (s.F.card:ℚ) ≠ 0 := by exact_mod_cast b
  rw [div_mul_eq_mul_div,mul_div_cancel₀ _ bn]

def Route.shiftSize (r : Route cost d) (p : ℕ × ℕ) : ℕ :=
  (p.2+1)*(r.step p.1).j

def Route.slot (r : Route cost d) (p : ℕ × ℕ) : Σ _ : ℕ, ℕ :=
  ⟨r.shiftSize p - 4,(r.step p.1).j - 1⟩

theorem Route.ordinary (r : Route cost d) (y : Selection m) (T : Finset (ℕ × ℕ))
    (P : ∀ j : ℕ, ℕ → Packet cost (j+4)) {B : ℚ} (b : 0 ≤ B)
    (mem : ∀ p ∈ T, p.1 ∈ r.idx)
    (validSlot : ∀ p ∈ T, 4 ≤ r.shiftSize p ∧ r.shiftSize p - 4 < N ∧
      (P (r.slot p).1 (r.slot p).2).group = (r.step p.1).F ∧
      (P (r.slot p).1 (r.slot p).2).copies = p.2+1)
    (ratio : ∀ i ∈ r.idx, ((r.step i).F.card:ℚ)/(r.step i).G.card ≤ B) :
    (∑ p ∈ T, (r.step p.1).part y p.2) ≤
      B*(∑ j ∈ range N, packetSum (P j) y) := by
  let S : Finset (Σ _ : ℕ, ℕ) := (range N).sigma (fun j => range (j+4))
  have eq : (∑ p ∈ S, B*(P p.1 p.2).share y) =
      B*(∑ j ∈ range N, packetSum (P j) y) := by
    unfold S packetSum
    rw [sum_sigma]
    simp only [mul_sum]
  rw [← eq]
  apply pack r.slot (fun p => mul_nonneg b ((P p.1 p.2).nonneg y))
  · intro p hp
    obtain ⟨l,w,_⟩ := validSlot p hp
    have z : (r.step p.1).j ≤ r.shiftSize p :=
      Nat.le_mul_of_pos_left _ (by omega)
    simp [slot,S]; omega
  · intro p hp q hq eq
    have e := congrArg Sigma.fst eq
    simp only [slot] at e
    have l := (validSlot p hp).1
    have w := (validSlot q hq).1
    have a : r.shiftSize p = r.shiftSize q := by omega
    have u : (r.step p.1).j - 1 = (r.step q.1).j - 1 :=
      congrArg (fun x : Σ _ : ℕ, ℕ => x.2) eq
    have v := (r.step p.1).pos
    have t := (r.step q.1).pos
    have j : (r.step p.1).j = (r.step q.1).j := by omega
    have i : p.1 = q.1 := by
      by_contra ne
      have := r.shift p.1 (mem p hp)
      have := r.shift q.1 (mem q hq)
      exact r.disjoint p.1 (mem p hp) q.1 (mem q hq) ne (by omega)
    unfold shiftSize at a
    rw [j] at a
    have := Nat.eq_of_mul_eq_mul_right t a
    exact Prod.ext i (by omega)
  intro p hp
  obtain ⟨_,_,g,t⟩ := validSlot p hp
  exact (r.step p.1).part_bound y _ _ g t (ratio p.1 (mem p hp))
#print axioms discard_bound
#print axioms Route.parts
#print axioms Route.ordinary

def Route.indexExtra (r : Route cost d) (T : Finset (ℕ × ℕ))
    (P : ∀ j : ℕ, ℕ → Packet cost (j+4)) (N : ℕ) : Prop :=
  ∀ p ∈ T, 4 ≤ r.shiftSize p ∧ r.shiftSize p - 4 < N ∧
    (P (r.slot p).1 (r.slot p).2).group = (r.step p.1).F ∧
    (P (r.slot p).1 (r.slot p).2).copies = p.2+1

theorem Route.extraDown (r : Route cost (-2)) (P : ∀ j : ℕ, ℕ → Packet cost (j+4))
    {B : ℚ} (b : 0 ≤ B) (validSlot : r.indexExtra (r.pairs M) P N)
    (ratio : ∀ i ∈ r.idx, ((r.step i).F.card:ℚ)/(r.step i).G.card ≤ B)
    (y : Selection m) (n : ℤ) (hy : valid cost M n y) :
    r.err y ≤ B*(∑ j ∈ range N, packetSum (P j) y) := by
  rw [r.parts y n hy]
  exact r.ordinary y _ P b (fun _ h => (mem_product.mp (mem_filter.mp h).1).1)
    validSlot ratio

theorem Route.extraUp (r : Route cost 1) (P : ∀ j : ℕ, ℕ → Packet cost (j+4))
    {B C : ℚ} (b : 0 ≤ B) (E : Packet cost 2) (k : ℕ) (exception : (k,0) ∈ r.pairs M)
    (g : E.group = (r.step k).F) (t : E.copies = 1)
    (special : ((r.step k).F.card:ℚ)/(r.step k).G.card ≤ C)
    (validSlot : r.indexExtra ((r.pairs M).erase (k,0)) P N)
    (ratio : ∀ i ∈ r.idx, ((r.step i).F.card:ℚ)/(r.step i).G.card ≤ B)
    (y : Selection m) (n : ℤ) (hy : valid cost M n y) :
    r.err y ≤ C*E.share y + B*(∑ j ∈ range N, packetSum (P j) y) := by
  rw [r.parts y n hy,← add_sum_erase _ _ exception]
  apply add_le_add ((r.step k).part_bound y E 0 g t special)
  exact r.ordinary y _ P b (fun _ h =>
    (mem_product.mp (mem_filter.mp (mem_erase.mp h).2).1).1) validSlot ratio
#print axioms Route.extraDown
#print axioms Route.extraUp
end Transfer
