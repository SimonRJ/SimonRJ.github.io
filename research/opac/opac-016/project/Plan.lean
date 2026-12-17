import Moves
namespace Transfer
open Finset OPAC016 CauchyProduct
set_option maxHeartbeats 1600000
variable {m : ℕ} {cost : Fin m → ℕ} {M : ℕ} {u : ZSeq}

structure Route (cost : Fin m → ℕ) (d : ℤ) where
  idx : Finset ℕ
  step : ℕ → Step cost
  shift : ∀ i ∈ idx, ((step i).k:ℤ) - (step i).j = d
  disjoint : ∀ i ∈ idx, ∀ j ∈ idx, i ≠ j → (step i).k ≠ (step j).k

variable {d : ℤ}
def Route.mass (r : Route cost d) (x y : Selection m) : ℚ :=
  ∑ i ∈ r.idx, (r.step i).mass x y
def Route.discard (r : Route cost d) (x : Selection m) : ℚ :=
  ∑ i ∈ r.idx, (∑ l ∈ (r.step i).G, (r.step i).blocked x l)/(r.step i).G.card
def Route.err (r : Route cost d) (y : Selection m) : ℚ :=
  ∑ i ∈ r.idx, (∑ k ∈ (r.step i).F, (r.step i).bonus y k)/(r.step i).G.card
def Route.cover (r : Route cost d) (x : Selection m) : ℚ :=
  ∑ i ∈ r.idx, occ (r.step i).F x

theorem Route.outgoing (r : Route cost d) (c : Counts cost M u) (n : ℤ)
    {x : Selection m} (hx : x ∈ c.row n) :
    r.cover x / total cost x ≤ (∑ y ∈ c.row (n+d), r.mass x y) + r.discard x := by
  unfold cover mass discard
  rw [sum_comm,← sum_add_distrib,div_eq_mul_inv,sum_mul]
  apply sum_le_sum
  intro i hi
  have w := (r.step i).outgoing c n hx
  rw [add_sub_assoc, r.shift i hi] at w
  rw [← div_eq_mul_inv]
  exact w

theorem Route.target (r : Route cost d) (y : Selection m) :
    (∑ i ∈ r.idx, occ (r.step i).G y) ≤ total cost y := by
  classical
  have disjoint : Set.PairwiseDisjoint (r.idx: Set ℕ) (fun i => (r.step i).G) := by
    intro i hi j hj ne
    exact disjoint_left.mpr fun l h k => r.disjoint i hi j hj ne
      (((r.step i).gg l h).symm.trans ((r.step j).gg l k))
  unfold occ
  rw [← sum_biUnion disjoint]
  apply occ_le
  intro l hl
  obtain ⟨i,_,h⟩ := mem_biUnion.mp hl
  rw [(r.step i).gg l h]
  exact (r.step i).pos'

theorem Route.incoming (r : Route cost d) (c : Counts cost M u) (n : ℤ)
    (y : Selection m) {B : ℚ} (b : 0 ≤ B)
    (ratio : ∀ i ∈ r.idx, ((r.step i).F.card:ℚ)/(r.step i).G.card ≤ B) :
    (∑ x ∈ c.row n, r.mass x y) ≤ B + r.err y := by
  have p : (∑ i ∈ r.idx, occ (r.step i).G y) / total cost y ≤ 1 := by
    rcases eq_or_lt_of_le (total_nonneg cost y) with e|lt
    · rw [← e,div_zero]; norm_num
    exact (div_le_iff₀ lt).2 (by simpa using r.target y)
  unfold mass err
  rw [sum_comm]
  apply (sum_le_sum fun i _ => (r.step i).incoming c n y).trans
  rw [sum_add_distrib]
  apply add_le_add_right
  calc
    _ ≤ ∑ i ∈ r.idx, occ (r.step i).G y / total cost y * B :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (ratio i hi)
        (div_nonneg (occ_nonneg ..) (total_nonneg ..))
    _ ≤ _ := by
      simp only [div_eq_mul_inv,← sum_mul]
      rw [← div_eq_mul_inv]
      exact mul_le_of_le_one_left b p

theorem total_pos {x : Selection m} {n : ℤ}
    (hx : valid cost M n x) (hn : 0 < n) : 0 < total cost x := by
  by_contra! z
  have eq : (∑ k, (cost k:ℤ) * x k) = 0 := by
    apply sum_eq_zero
    intro i _
    by_cases p : 0 < cost i
    · by_cases q : 0 < x i
      · have w := one_le_total p q; linarith
      simp [Nat.eq_zero_of_not_pos q]
    simp [Nat.eq_zero_of_not_pos p]
  rw [hx.2.1] at eq; omega

def Route.sources (r : Route cost d) : Finset (Fin m) :=
  r.idx.biUnion fun i => (r.step i).F

theorem Route.cover_eq (r : Route cost d) (x : Selection m) :
    r.cover x = occ r.sources x := by
  have disjoint : Set.PairwiseDisjoint (r.idx: Set ℕ) (fun i => (r.step i).F) := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro l h k
    have e := ((r.step i).fg l h).symm.trans ((r.step j).fg l k)
    apply r.disjoint i hi j hj ne
    have := r.shift i hi
    have := r.shift j hj
    omega
  unfold cover occ sources
  rw [sum_biUnion disjoint]

theorem covers (r : Route cost 1) (s : Route cost (-2)) (x : Selection m)
    (h : ∀ i, 0 < cost i → i ∈ r.sources ∨ i ∈ s.sources) :
    total cost x ≤ r.cover x + s.cover x := by
  rw [r.cover_eq,s.cover_eq]
  have e (t : Finset (Fin m)) : occ t x = ∑ i, if i ∈ t then (x i:ℚ) else 0 := by
    rw [← sum_filter]
    have eq : {i ∈ (univ : Finset (Fin m)) | i ∈ t} = t := by ext; simp
    rw [eq]; rfl
  rw [e,e,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases p : 0 < cost i
  · rcases h i p with z | z
    · rw [if_pos p,if_pos z]; split <;> simp
    rw [if_pos p,if_pos z]; split <;> simp
  rw [if_neg p]; split_ifs <;> positivity

/-- The remaining finite index conditions for using the one-label transfer.
The bookkeeping bounds concern sums of ordinary occupancies only, with no
flow variables or comparisons of coefficients on different rows. -/
structure Plan (cost : Fin m → ℕ) (M : ℕ) (b a : ℤ) (N : ℕ) where
  z : Fin m
  free : cost z = 0
  up : Route cost 1
  down : Route cost (-2)
  cover : ∀ i, 0 < cost i → i ∈ up.sources ∨ i ∈ down.sources
  ratioUp : ∀ i ∈ up.idx, ((up.step i).F.card:ℚ)/(up.step i).G.card ≤ 47/(10*(a:ℚ))
  ratioDown : ∀ i ∈ down.idx, ((down.step i).F.card:ℚ)/(down.step i).G.card ≤
    7*(a:ℚ)^2/25
  fail : ∀ j : ℕ, Packet cost (j+3)
  exceptional : Packet cost 2
  upExtra : ∀ j : ℕ, ℕ → Packet cost (j+4)
  downExtra : ∀ j : ℕ, ℕ → Packet cost (j+4)
  blocked : ∀ x n, valid cost M n x →
    up.discard x + down.discard x ≤ 2*(∑ j ∈ range N, (fail j).share x)
  extraUp : ∀ y n, valid cost M n y →
    up.err y ≤ 9/(4*(b:ℚ))*exceptional.share y +
      47/(10*(a:ℚ))*(∑ j ∈ range N, packetSum (upExtra j) y)
  extraDown : ∀ y n, valid cost M n y →
    down.err y ≤ 7*(a:ℚ)^2/25*(∑ j ∈ range N, packetSum (downExtra j) y)

variable {a n : ℤ} {N : ℕ}

theorem Plan.toFlow (p : Plan cost M (u 1) a N) (c : Counts cost M u) (ha : 12 ≤ a)
    (hn : 4 ≤ n) : Nonempty (Flow c n a N) := by
  refine ⟨⟨p.z,p.free,p.up.mass,p.down.mass,p.fail,p.exceptional,p.upExtra,p.downExtra,
    ?_,?_,?_⟩⟩
  · intro x hx
    have t := (c.mem ..).mp hx
    have pos := total_pos t (by omega)
    have q : 1 ≤ (p.up.cover x + p.down.cover x) / total cost x := (le_div_iff₀ pos).2 (by simpa using covers p.up p.down x p.cover)
    rw [add_div] at q
    have u1 := p.up.outgoing c n hx
    have u2 := p.down.outgoing c n hx
    rw [show n+(-2)=n-2 by omega] at u2
    linarith only [u1,u2,q,p.blocked x n t]
  · intro y hy
    have b : (0:ℚ) < 10*(a:ℚ) := by exact_mod_cast (show 0 < 10*a by omega)
    have w := p.up.incoming c n y (div_nonneg (by norm_num) b.le) p.ratioUp
    have f := add_le_add (le_refl (47/(10*(a:ℚ)))) (p.extraUp y (n+1) ((c.mem ..).mp hy))
    have z := mul_le_mul_of_nonneg_left (w.trans f) b.le
    rw [mul_add,mul_div_cancel₀ _ b.ne',mul_add,← mul_assoc _ (47/(10*(a:ℚ))),mul_div_cancel₀ _ b.ne'] at z
    linarith only [z]
  intro y hy
  have w := p.down.incoming c n y (B:=7*(a:ℚ)^2/25) (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by norm_num)) p.ratioDown
  have z := p.extraDown y (n-2) ((c.mem ..).mp hy)
  linarith only [w,z]

theorem Entry.atomOfPlans (h : Entry u d) (c : Counts cost M u)
    (plans : ∀ a, 12 ≤ a → 5*a ≤ 7*u 1 → ∃ N, Nonempty (Plan cost M (u 1) a N)) :
    Atom u d := by
  apply h.atomOfFlow c
  intro a ha hab n hn _ _
  obtain ⟨N,⟨p⟩⟩ := plans a ha hab
  exact ⟨N,p.toFlow c ha hn⟩
#print axioms Route.outgoing
#print axioms Route.incoming
#print axioms Plan.toFlow
#print axioms Entry.atomOfPlans
end Transfer
