import Occupancy
namespace Transfer
open Finset OPAC016 CauchyProduct
set_option maxHeartbeats 1600000
variable {m : ℕ} {cost : Fin m → ℕ} {M : ℕ} {u : ZSeq}

def total (cost : Fin m → ℕ) (x : Selection m) : ℚ :=
  ∑ i, if 0 < cost i then (x i:ℚ) else 0

def occ (G : Finset (Fin m)) (x : Selection m) : ℚ :=
  ∑ k ∈ G, (x k:ℚ)

theorem occ_nonneg (G : Finset (Fin m)) (x : Selection m) : 0 ≤ occ G x :=
  sum_nonneg (fun _ _ => Nat.cast_nonneg _)

theorem total_nonneg (cost : Fin m → ℕ) (x : Selection m) : 0 ≤ total cost x := by
  apply sum_nonneg
  intro i _
  split <;> positivity

theorem occ_le {G : Finset (Fin m)} (hg : ∀ i ∈ G, 0 < cost i) (x : Selection m) :
    occ G x ≤ total cost x := by
  unfold occ total
  calc
    _ = ∑ i ∈ G, if 0 < cost i then (x i:ℚ) else 0 :=
      sum_congr rfl fun i h => (if_pos (hg i h)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => by
      split <;> positivity

theorem one_le_total {i : Fin m} {x : Selection m} (hi : 0 < cost i) (hx : 0 < x i) :
    1 ≤ total cost x := by
  have p : occ {i} x ≤ total cost x := occ_le (by simpa using hi) _
  simp [occ] at p
  exact le_trans (by exact_mod_cast hx) p

/-- Changing the occupied source label i to k. -/
def move (i k : Fin m) (x : Selection m) := zeroOut i k 1 x

theorem move_reverse {i k : Fin m} {x : Selection m} (hx : 0 < x i) :
    move k i (move i k x) = x := by
  funext l
  simp only [move,zeroOut]
  split_ifs <;> subst_vars <;> omega

theorem move_total {i k : Fin m} {x : Selection m} (hi : 0 < cost i) (hk : 0 < cost k)
    (hx : 0 < x i) : total cost (move i k x) = total cost x := by
  have e (l : Fin m) :
      (if 0 < cost l then (move i k x l:ℚ) else 0) + (if l=i then 1 else 0) =
      (if 0 < cost l then (x l:ℚ) else 0) + (if l=k then 1 else 0) := by
    by_cases b : l=i
    · subst l
      simp only [move,zeroOut,if_pos hi,if_pos rfl]
      split_ifs <;> norm_cast <;> omega
    by_cases c : l=k
    · subst l; simp [move,zeroOut,b,hk]
    simp [move,zeroOut,b,c]
  have y := sum_congr (s₁:=univ) rfl (fun l _ => e l)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true,add_left_inj] at y
  exact y

theorem valid_move {i k : Fin m} {n : ℤ} {x : Selection m}
    (hx : valid cost M n x) (hp : 0 < x i) (free : cost k % 2 = 1 → x k = 0) :
    valid cost M (n+(cost k:ℤ)-cost i) (move i k x) := by
  have eq (l : Fin m) : move i k x l + (if l=i then 1 else 0) =
      x l + (if l=k then 1 else 0) := by
    unfold move zeroOut; split_ifs <;> subst_vars <;> omega
  refine ⟨?_,?_,?_⟩
  · have t := sum_congr (s₁ := univ) rfl fun l _ => eq l
    simp [sum_add_distrib,hx.1] at t; exact t
  · have w (l : Fin m) :
        (cost l:ℤ)*move i k x l + (if l=i then (cost l:ℤ) else 0) =
        (cost l:ℤ)*x l + (if l=k then (cost l:ℤ) else 0) := by
      have e := congrArg (fun p : ℕ => (cost l:ℤ)*p) (eq l)
      simpa [mul_add,mul_ite] using e
    have t := sum_congr (s₁ := univ) rfl fun l _ => w l
    simp [sum_add_distrib,hx.2.1] at t
    linarith
  intro l hl
  have b := hx.2.2 l hl
  by_cases e : l=k
  · subst l; simp [move,zeroOut,free hl]
  simp only [move,zeroOut,if_neg e]; omega

structure Step (cost : Fin m → ℕ) where
  j : ℕ
  k : ℕ
  pos : 0 < j
  pos' : 0 < k
  neq : j ≠ k
  F : Finset (Fin m)
  G : Finset (Fin m)
  fg : ∀ i ∈ F, cost i = j
  gg : ∀ l ∈ G, cost l = k
  nonempty : G.Nonempty


def Step.weight (s : Step cost) (i l : Fin m) (x y : Selection m) : ℚ :=
  if 0 < x i ∧ y = move i l x then (x i : ℚ) / total cost x / s.G.card else 0

def Step.mass (s : Step cost) (x y : Selection m) : ℚ :=
  ∑ i ∈ s.F, ∑ l ∈ s.G, s.weight i l x y

def Step.bonus (s : Step cost) (y : Selection m) (i : Fin m) : ℚ :=
  if s.j % 2 = 1 then 0 else (y i:ℚ)

theorem Step.weight_nn (s : Step cost) (i l : Fin m) (x y : Selection m) :
    0 ≤ s.weight i l x y := by
  unfold weight
  have := total_nonneg cost x
  split
  · exact div_nonneg (div_nonneg (Nat.cast_nonneg _) this) (Nat.cast_nonneg _)
  exact le_rfl

theorem Step.bonus_nn (s : Step cost) (y : Selection m) (i : Fin m) :
    0 ≤ s.bonus y i := by unfold bonus; split <;> positivity

theorem Step.reverse_bound (s : Step cost) (c : Counts cost M u)
    {i l : Fin m} (hi : i ∈ s.F) (hl : l ∈ s.G) (y : Selection m) (n : ℤ) :
    (∑ x ∈ c.row n, s.weight i l x y) ≤
    (y l:ℚ)/total cost y * (1+s.bonus y i) / s.G.card := by
  have t := total_nonneg cost y
  have p := s.bonus_nn y i
  let B := (y l:ℚ)/total cost y * (1+s.bonus y i) / s.G.card
  have pb : 0 ≤ B := div_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) t) (by positivity)) (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ x ∈ c.row n, if x = move l i y then B else 0 := by
      apply sum_le_sum
      intro x hx
      unfold weight
      split
      next H =>
        obtain ⟨hp,eq⟩ := H
        have wi : 0 < cost i := by rw [s.fg i hi]; exact s.pos
        have wl : 0 < cost l := by rw [s.gg l hl]; exact s.pos'
        have a : x = move l i y := by rw [eq,move_reverse hp]
        rw [if_pos a]
        have k : (1:ℚ) ≤ y l := by
          rw [eq]; simp [move,zeroOut]
        have b : (x i:ℚ) ≤ 1 + s.bonus y i := by
          unfold bonus
          split
          next h =>
            rw [add_zero]
            exact_mod_cast ((c.mem x n).mp hx).2.2 i (by rwa [s.fg i hi])
          rw [a]
          simp [move,zeroOut]; norm_cast; omega
        unfold B
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        rw [div_mul_eq_mul_div,show total cost y = total cost x by
          rw [eq,move_total wi wl hp]]
        apply div_le_div_of_nonneg_right _ (total_nonneg cost x)
        simpa only [one_mul] using mul_le_mul k b (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      split <;> exact le_of_lt_or_eq (by first | exact pb.lt_or_eq | exact Or.inr rfl)
    _ ≤ _ := by rw [sum_ite_eq']; split <;> first | exact le_rfl | exact pb

theorem Step.incoming (s : Step cost) (c : Counts cost M u) (n : ℤ) (y : Selection m) :
    (∑ x ∈ c.row n, s.mass x y) ≤ occ s.G y / total cost y *
      ((s.F.card:ℚ)/s.G.card) + (∑ i ∈ s.F, s.bonus y i)/s.G.card := by
  unfold mass
  rw [sum_comm]
  have p : occ s.G y / total cost y ≤ 1 := by
    have w : occ s.G y ≤ total cost y :=
      occ_le (fun i h => by rw [s.gg i h]; exact s.pos') y
    rcases eq_or_lt_of_le (total_nonneg cost y) with e|lt
    · rw [← e,div_zero]; norm_num
    exact (div_le_iff₀ lt).2 (by simpa using w)
  calc
    _ ≤ ∑ i ∈ s.F, (occ s.G y / total cost y / s.G.card + s.bonus y i / s.G.card) := by
      apply sum_le_sum
      intro i hi
      rw [sum_comm]
      apply (sum_le_sum fun l hl => s.reverse_bound c hi hl y n).trans
      simp only [div_eq_mul_inv,← sum_mul,← add_mul]
      apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (Nat.cast_nonneg _))
      rw [mul_add,mul_one]
      apply add_le_add_left
      rw [← div_eq_mul_inv]
      exact mul_le_of_le_one_left (s.bonus_nn y i) p
    _ = _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      simp only [div_eq_mul_inv,← sum_mul]
      ring

def Step.blocked (s : Step cost) (x : Selection m) (l : Fin m) : ℚ :=
  if s.k % 2 = 1 ∧ 0 < x l then 1 else 0

theorem Step.forward_bound (s : Step cost) (c : Counts cost M u)
    {i l : Fin m} (hi : i ∈ s.F) (hl : l ∈ s.G) (n : ℤ)
    {x : Selection m} (hx : x ∈ c.row n) :
    (x i:ℚ) / total cost x / s.G.card ≤
      (∑ y ∈ c.row (n+s.k-s.j), s.weight i l x y) +
        (x i:ℚ) / total cost x / s.G.card * s.blocked x l := by
  have q : 0 ≤ ∑ y ∈ c.row (n+s.k-s.j), s.weight i l x y :=
    sum_nonneg fun y _ => s.weight_nn .. 
  unfold blocked
  split
  next => rw [mul_one]; exact le_add_of_nonneg_left q
  next h =>
    rw [mul_zero,add_zero]
    by_cases b : 0 < x i
    · have a := valid_move (i:=i) (k:=l) ((c.mem ..).mp hx) b
        (by rw [s.gg l hl]; intro w; exact Nat.eq_zero_of_not_pos fun z => h ⟨w,z⟩)
      rw [s.fg i hi,s.gg l hl] at a
      have mem := (c.mem ..).mpr a
      simp [weight,b,mem]
    have e : x i = 0 := by omega
    simpa [e] using q

theorem Step.outgoing (s : Step cost) (c : Counts cost M u) (n : ℤ)
    {x : Selection m} (hx : x ∈ c.row n) :
    occ s.F x / total cost x ≤
      (∑ y ∈ c.row (n+s.k-s.j), s.mass x y) +
        (∑ l ∈ s.G, s.blocked x l)/s.G.card := by
  have p : occ s.F x / total cost x ≤ 1 := by
    have w : occ s.F x ≤ total cost x :=
      occ_le (fun i h => by rw [s.fg i h]; exact s.pos) x
    rcases eq_or_lt_of_le (total_nonneg cost x) with e|lt
    · rw [← e,div_zero]; norm_num
    exact (div_le_iff₀ lt).2 (by simpa using w)
  have b : 0 ≤ ∑ l ∈ s.G, s.blocked x l :=
    sum_nonneg fun l _ => by unfold blocked; split <;> norm_num
  have G : (s.G.card:ℚ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr s.nonempty
  have q := sum_le_sum fun i hi => sum_le_sum fun l hl => s.forward_bound c hi hl n hx
  have r : ∀ i : Fin m, (∑ l ∈ s.G, (x i:ℚ) / total cost x / s.G.card) =
      (x i:ℚ)/total cost x := by
    intro i; rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ G]
  simp only [r,sum_add_distrib] at q
  calc
    _ = ∑ i ∈ s.F, (x i:ℚ)/total cost x := by
      simp only [occ,div_eq_mul_inv,sum_mul]
    _ ≤ _ := q
    _ ≤ _ := by
      apply add_le_add
      · unfold mass
        rw [sum_comm (s:=c.row _) (t:=s.F)]
        apply sum_le_sum
        intro i _
        rw [sum_comm]
      simp only [← mul_sum,div_eq_mul_inv,← sum_mul]
      rw [mul_right_comm]
      apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (Nat.cast_nonneg _))
      rw [← div_eq_mul_inv]
      exact mul_le_of_le_one_left b p
#print axioms Step.incoming
#print axioms Step.outgoing
end Transfer
