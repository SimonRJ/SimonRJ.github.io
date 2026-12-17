import LinearTerm

/-!
Signed version of the logarithmic ratio criterion. The cost of a positive
coefficient bⱼ is (j−1)bⱼ T^(j−1). A negative coefficient is charged
j|bⱼ| T^(j−1). Only negative terms reduce the multiplier's lower bound.
-/
namespace LogRatios
open Finset
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

def posPart (b : ℕ → F) := fun i => max (b i) 0
def negPart (b : ℕ → F) := fun i => max (-b i) 0

def signedBudget (b : ℕ → F) (N : ℕ) (T : F) :=
  budget (negPart b) N T + slope (posPart b) N T

def rawMultiplier (R b : ℕ → F) (N n : ℕ) :=
  b 1 + ∑ i ∈ range (N-1), b (i+2) * product R n (i+1)

private theorem pos_minus_neg (b : ℕ → F) (i : ℕ) : posPart b i - negPart b i = b i := by
  unfold posPart negPart
  rcases le_total 0 (b i) with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]

private theorem pos_add_neg (b : ℕ → F) (i : ℕ) : |posPart b i| + |negPart b i| = |b i| := by
  unfold posPart negPart
  rcases le_total 0 (b i) with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),abs_zero,add_zero]
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),abs_zero,zero_add,abs_neg]

theorem signed_split (b : ℕ → F) (N : ℕ) (T : F) :
    signedBudget b N T + cost (posPart b) N T = budget b N T := by
  unfold signedBudget
  rw [add_assoc, add_comm (slope _ _ _), split]
  unfold budget
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [←add_mul,←add_mul,add_comm |negPart b (i+2)|,pos_add_neg]

private theorem raw_split (R b : ℕ → F) (N n : ℕ) :
    rawMultiplier R b N n =
      b 1 + (multiplier R (posPart b) N n - multiplier R (negPart b) N n) := by
  unfold rawMultiplier multiplier
  rw [add_sub_add_left_eq_sub, ←sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [←sub_mul,pos_minus_neg]

omit [IsStrictOrderedRing F] in
private theorem raw_equation (a b : ℕ → F) (N n : ℕ) (rec : Recurrence a b N)
    (hn : n < N) (pos : ∀ l ≤ n, 0 < a l) :
    ((n : F)+1)*a (n+1) = a n * rawMultiplier (ratio a) b N n := by
  rw [rec n hn, sum_range_succ', Nat.sub_zero, add_comm, mul_comm (b 1),
      rawMultiplier, mul_add, Finset.mul_sum]
  congr 1
  have sub : range n ⊆ range (N-1) := range_mono (by omega)
  refine Eq.trans ?_ (sum_subset (f:= fun i => a n * (b (i+2) * product (ratio a) n (i+1))) sub ?_)
  · apply sum_congr rfl
    intro i hi
    dsimp only
    rw [mul_left_comm (a n), cancel a n (i+1) pos (by simp at hi; omega)]
  · intro i _ hi
    dsimp only
    rw [product_zero a n (i+1) (by simp at hi; omega), mul_zero, mul_zero]

private theorem raw_normalized (a b : ℕ → F) (N n : ℕ) (rec : Recurrence a b N)
    (hn : n ≤ N) (pos : ∀ l ≤ n, 0 < a l) :
    ratio a n * rawMultiplier (ratio a) b N (n-1) = (n : F) := by
  cases n with
  | zero => simp [ratio]
  | succ k =>
    have h := raw_equation a b N k rec hn (fun i hi => pos i (by omega))
    apply mul_right_cancel₀ (pos (k+1) le_rfl).ne'
    rw [mul_right_comm,ratio,div_mul_cancel₀ _ (pos (k+1) le_rfl).ne', Nat.cast_succ,
        Nat.add_sub_cancel]
    exact h.symm

private theorem Control.nonneg {a : ℕ → F} {n : ℕ} {T L : F} (h : Control a n T L)
    (i : ℕ) (hi : i ≤ n) : 0 ≤ ratio a i := by
  cases i with
  | zero => simp [ratio]
  | succ i => exact (div_pos (h.positive i (by omega)) (h.positive _ hi)).le

omit [IsStrictOrderedRing F] in
private theorem Control.rises {a : ℕ → F} {n : ℕ} {T L : F} (h : Control a n T L)
    (i : ℕ) (hi : i ≤ n) : ratio a (i-1) ≤ ratio a i := by
  cases i with
  | zero => simp
  | succ i => exact (h.increase i (by omega)).le

private theorem Control.products {a : ℕ → F} {n : ℕ} {T L : F} (h : Control a n T L)
    (k : ℕ) : 0 ≤ product (ratio a) (n-1) k ∧
      product (ratio a) (n-1) k ≤ product (ratio a) n k := by
  induction k with
  | zero => simp [product]
  | succ i ih =>
    rw [product,product]
    have u := h.nonneg (n-1-i) (by omega)
    have v := h.rises (n-i) (by omega)
    rw [show n-i-1=n-1-i by omega] at v
    exact ⟨mul_nonneg ih.1 u, mul_le_mul ih.2 v u (ih.1.trans ih.2)⟩

private theorem Control.multiplier_mono {a : ℕ → F} {n : ℕ} {T L : F} (h : Control a n T L)
    (b : ℕ → F) (nn : ∀ i, 0 ≤ b i) (N : ℕ) :
    1 ≤ multiplier (ratio a) b N (n-1) ∧
      multiplier (ratio a) b N (n-1) ≤ multiplier (ratio a) b N n := by
  constructor
  · apply le_add_of_nonneg_right
    apply sum_nonneg
    intro i _
    exact mul_nonneg (nn _) (h.products (i+1)).1
  · unfold multiplier
    apply add_le_add_left
    apply sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (h.products (i+1)).2 (nn _)

private theorem Control.scaledChange {a : ℕ → F} {n : ℕ} {T L : F} (h : Control a n T L)
    (b : ℕ → F) (nn : ∀ i, 0 ≤ b i) (N : ℕ) :
    let x := ratio a n * (multiplier (ratio a) b N n - multiplier (ratio a) b N (n-1))
    0 ≤ x ∧ x ≤ L*slope b N T := by
  have d := multiplier_change (ratio a) b N n T L h.small h.steps
  exact ⟨mul_nonneg (h.nonneg n le_rfl) (sub_nonneg.mpr (h.multiplier_mono b nn N).2),
    (abs_le.mp d).2⟩

private theorem Control.signedChange {a : ℕ → F} {n : ℕ} {T L : F} (h : Control a n T L)
    (b : ℕ → F) (N : ℕ) :
    let x := ratio a n * (rawMultiplier (ratio a) b N n - rawMultiplier (ratio a) b N (n-1))
    (-(L*slope (negPart b) N T)) ≤ x ∧ x ≤ L*slope (posPart b) N T := by
  have p := h.scaledChange (posPart b) (fun _ => le_max_right _ _) N
  have m := h.scaledChange (negPart b) (fun _ => le_max_right _ _) N
  dsimp only at p m ⊢
  rw [raw_split, raw_split]
  constructor <;> linarith only [p.1,p.2,m.1,m.2]

private theorem Control.floorRaw {a : ℕ → F} {n : ℕ} {T L : F} (h : Control a n T L)
    (b : ℕ → F) (N : ℕ) :
    b 1 - cost (negPart b) N T ≤ rawMultiplier (ratio a) b N n := by
  have p := h.multiplier_mono (posPart b) (fun _ => le_max_right _ _) N
  have m : |∑ i ∈ range (N-1), negPart b (i+2)*product (ratio a) n (i+1)| ≤
      cost (negPart b) N T := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    rw [abs_of_nonneg (mul_nonneg (show 0 ≤ negPart b (i+2) from le_max_right _ _)
      ((h.products (i+1)).1.trans (h.products (i+1)).2)),
      abs_of_nonneg (show 0 ≤ negPart b (i+2) from le_max_right _ _)]
    exact mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (product_bound _ n T h.small _)) (le_max_right _ _)
  rw [raw_split]
  unfold multiplier at p ⊢
  linarith only [p.1,p.2,(abs_le.mp m).2]

private theorem signed_induct (a b : ℕ → F) (N : ℕ) (T L : F)
    (rec : Recurrence a b N) (init : 0 < a 0)
    (ht : 0 ≤ T) (hl : 0 ≤ L) (floor : cost (negPart b) N T < b 1)
    (size : (N : F) ≤ T*(b 1-cost (negPart b) N T))
    (margin : 1 ≤ L*(b 1-cost (negPart b) N T-slope (negPart b) N T))
    (strict : L*slope (posPart b) N T < 1) :
    Control a N T L := by
  suffices ∀ n ≤ N, Control a n T L from this N le_rfl
  intro n
  induction n with
  | zero =>
    intro _
    constructor
    · intro i hi; rw [show i = 0 by omega]; exact init
    · intro i hi; simpa [show i = 0 by omega, ratio] using ht
    · intro i hi; simpa [show i = 0 by omega, ratio] using hl
    · intro i hi; omega
  | succ n ih =>
    intro hn
    have h := ih (by omega)
    let R := ratio a
    let B := rawMultiplier R b N n
    let A := rawMultiplier R b N (n-1)
    have floorB : b 1 - cost (negPart b) N T ≤ B := h.floorRaw b N
    have bp : 0 < B := by linarith only [floorB,floor]
    have eq : ((n:F)+1)*a (n+1) = a n * B := raw_equation a b N n rec hn h.positive
    have next : 0 < a (n+1) := by
      have hnpos : 0 < ((n:F)+1)*a (n+1) := eq.symm ▸ mul_pos (h.positive n le_rfl) bp
      exact pos_of_mul_pos_right hnpos (by positivity)
    have pos : ∀ i ≤ n+1, 0 < a i := by
      intro i hi
      rcases eq_or_lt_of_le hi with rfl|h'
      · exact next
      exact h.positive i (by omega)
    have old : R n * A = (n:F) := raw_normalized a b N n rec (by omega) h.positive
    have new : R (n+1)*B = ((n+1:ℕ):F) := raw_normalized a b N (n+1) rec hn pos
    have out : |R (n+1)| ≤ T := by
      have posR : 0 < R (n+1) := div_pos (h.positive n le_rfl) next
      rw [abs_of_pos posR]
      apply le_of_mul_le_mul_right _ bp
      rw [new]
      exact (Nat.cast_le.mpr hn).trans (size.trans (mul_le_mul_of_nonneg_left floorB ht))
    have change : (-(L*slope (negPart b) N T)) ≤ R n * (B-A) ∧ R n * (B-A) ≤ L*slope (posPart b) N T := h.signedChange b N
    have transfer : (R (n+1)-R n)*B = 1 - R n * (B-A) := by
      rw [Nat.cast_succ] at new
      linarith only [new,old]
    have up : R n < R (n+1) := by
      have k : 0 < (R (n+1)-R n)*B := by
        rw [transfer]
        linarith only [change.2,strict]
      exact sub_pos.mp (pos_of_mul_pos_left k bp.le)
    have cap : R (n+1)-R n ≤ L := by
      apply le_of_mul_le_mul_right _ bp
      rw [transfer]
      have k := mul_le_mul_of_nonneg_left floorB hl
      linarith only [change.1,margin,k]
    refine ⟨pos,?_,?_,?_⟩
    · intro i hi
      rcases eq_or_lt_of_le hi with rfl|h'
      · exact out
      exact h.small i (by omega)
    · intro i hi
      rcases eq_or_lt_of_le hi with rfl|h'
      · rw [Nat.add_sub_cancel,abs_of_pos (sub_pos.mpr up)]
        exact cap
      exact h.steps i (by omega)
    · intro i hi
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h'
      · exact up
      exact h.increase i h'

theorem signedControl (a b : ℕ → F) (N : ℕ) (T : F) (rec : Recurrence a b N)
    (init : 0 < a 0) (ht : 0 ≤ T)
    (size : (N : F) ≤ T*(b 1-cost (negPart b) N T))
    (gap : signedBudget b N T < b 1) :
    Control a N T (b 1-budget (negPart b) N T)⁻¹ := by
  have nonneg (x : ℕ → F) : 0 ≤ slope x N T :=
    (cost_nonneg x N T ht).trans (cost_le_slope x N T ht)
  unfold signedBudget at gap
  have p : 0 < b 1 - budget (negPart b) N T := by linarith only [gap,nonneg (posPart b)]
  have floor : cost (negPart b) N T < b 1 := by
    rw [←split] at p
    linarith only [p,nonneg (negPart b)]
  have strict := mul_lt_mul_of_pos_left
    (show slope (posPart b) N T < b 1 - budget (negPart b) N T by linarith only [gap])
    (inv_pos.mpr p)
  rw [inv_mul_cancel₀ p.ne'] at strict
  refine signed_induct a b N T _ rec init ht (inv_pos.mpr p).le floor size ?_ strict
  rw [sub_sub,split,inv_mul_cancel₀ p.ne']

theorem signedBounds (b : ℕ → F) (N : ℕ) (T : F) (ht : 0 ≤ T) :
    2*cost (negPart b) N T ≤ signedBudget b N T ∧ signedBudget b N T ≤ budget b N T := by
  constructor
  · unfold signedBudget
    rw [←split]
    have u := cost_le_slope (negPart b) N T ht
    have v := (cost_nonneg (posPart b) N T ht).trans (cost_le_slope _ _ _ ht)
    linarith only [u,v]
  · rw [← signed_split]
    exact le_add_of_nonneg_right (cost_nonneg _ _ _ ht)

theorem fourFifths (a b : ℕ → F) (N : ℕ) (T : F) (rec : Recurrence a b N)
    (init : 0 < a 0) (ht : 0 ≤ T)
    (size : 5*(N : F) ≤ 3*T*b 1)
    (bound : 5*signedBudget b N T < 4*b 1) :
    Control a N T (b 1-budget (negPart b) N T)⁻¹ := by
  obtain ⟨u,_⟩ := signedBounds b N T ht
  have v := cost_nonneg (negPart b) N T ht
  refine signedControl a b N T rec init ht ?_ (by linarith only [u,v,bound])
  have p : 5*cost (negPart b) N T ≤ 2*b 1 := by linarith only [u,bound]
  linarith only [size,mul_le_mul_of_nonneg_left p ht]

def thirdEdge (r s : ℕ) := min r s / 50

theorem third_size (r s : ℕ) (B : F) (h : (min r s : ℕ) ≤ 10*B) :
    5*(thirdEdge r s : F) ≤ 3*(1/3)*B := by
  have u : thirdEdge r s * 50 ≤ min r s := Nat.div_mul_le_self _ _
  have v : (thirdEdge r s : F)*50 ≤ ((min r s : ℕ) : F) := by exact_mod_cast u
  linarith only [h,v]

theorem third_minors (a b : ℕ → F) (r s : ℕ)
    (rec : Recurrence a b (thirdEdge r s)) (init : 0 < a 0)
    (linear : (min r s : ℕ) ≤ 10*b 1)
    (bound : 5 * budget b (thirdEdge r s) (1/3) < 4*b 1) :
    (∀ i ≤ thirdEdge r s, 0 < a i) ∧
    (∀ i, 0 < i → i < thirdEdge r s → a (i-1)*a (i+1) < a i*a i) := by
  have ht : (0:F) ≤ 1/3 := by positivity
  have h := fourFifths a b (thirdEdge r s) (1/3) rec init ht (third_size r s (b 1) linear)
    (by linarith only [bound,(signedBounds b (thirdEdge r s) (1/3) ht).2])
  exact ⟨h.positive,h.minor⟩

theorem thirdLowMinors (r s a b : ℕ) (A B : ℕ → F) (hr : 16 ≤ r) (hs : 33 ≤ s)
    (apos : 1 ≤ a) (ha : 2*a ≤ r) (hb : r*(r-3) ≤ 6*b)
    (start : A 0 = (Nat.multichoose a (s-1):F))
    (entry : (r:F)*A 1 =
      (Nat.multichoose a s:F)+b*(Nat.multichoose a (s-2):F)-Nat.multichoose a (s-1))
    (rec : Recurrence A B (thirdEdge r s))
    (bound : 5 * budget B (thirdEdge r s) (1/3) < 4*B 1) :
    ∀ i, 0 < i → i < thirdEdge r s → A (i-1)*A (i+1) < A i*A i := by
  intro i hi hj
  have h := rec 0 (by omega)
  simp [start] at h
  rw [h, ← mul_assoc] at entry
  have linear := multi_linear r s a b (B 1) hr hs apos ha hb entry
  have p : 0 < A 0 := by
    rw [start, Nat.multichoose_eq]
    exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  exact (third_minors A B r s rec p linear bound).2 i hi hj

#print axioms signed_split
#print axioms signedControl
#print axioms signedBounds
#print axioms fourFifths
#print axioms third_size
#print axioms third_minors
#print axioms thirdLowMinors
end LogRatios
