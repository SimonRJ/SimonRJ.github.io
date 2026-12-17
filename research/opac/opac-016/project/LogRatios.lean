import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A finite coefficient criterion for strict log-concavity. All indices of b
are shifted by two in the error sums, so the first is b 2. The signed
recurrence is the coefficient identity from x A' = A * ∑ bⱼ xʲ.
-/

namespace LogRatios
open Finset
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

def Recurrence (a b : ℕ → F) (N : ℕ) : Prop :=
  ∀ n < N, ((n : F)+1)*a (n+1) =
    ∑ i ∈ range (n+1), b (i+1) * a (n-i)

def cost (b : ℕ → F) (N : ℕ) (T : F) :=
  ∑ i ∈ range (N-1), |b (i+2)| * T^(i+1)

def slope (b : ℕ → F) (N : ℕ) (T : F) :=
  ∑ i ∈ range (N-1), |b (i+2)| * ((i : F)+1) * T^(i+1)

def budget (b : ℕ → F) (N : ℕ) (T : F) :=
  ∑ i ∈ range (N-1), |b (i+2)| * ((i : F)+2) * T^(i+1)

def ratio (a : ℕ → F) : ℕ → F
  | 0 => 0
  | n+1 => a n / a (n+1)

def product (R : ℕ → F) (n : ℕ) : ℕ → F
  | 0 => 1
  | k+1 => product R n k * R (n-k)

def multiplier (R b : ℕ → F) (N n : ℕ) :=
  1 + ∑ i ∈ range (N-1), b (i+2) * product R n (i+1)

private theorem absProduct (x y : F) : |x*y| = |x| * |y| := by
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · rw [abs_of_nonneg hx,abs_of_nonneg hy,abs_of_nonneg (mul_nonneg hx hy)]
  · rw [abs_of_nonneg hx,abs_of_nonpos hy,
        abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hx hy),mul_neg]
  · rw [abs_of_nonpos hx,abs_of_nonneg hy,
        abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hx hy),neg_mul]
  · rw [abs_of_nonpos hx,abs_of_nonpos hy,
        abs_of_nonneg (mul_nonneg_of_nonpos_of_nonpos hx hy),neg_mul_neg]

omit [IsStrictOrderedRing F] in
theorem product_zero (a : ℕ → F) (n k : ℕ) (h : n < k) :
    product (ratio a) n k = 0 := by
  cases k with
  | zero => omega
  | succ k => rw [product, Nat.sub_eq_zero_of_le (by omega), ratio, mul_zero]

omit [IsStrictOrderedRing F] in
theorem cancel (a : ℕ → F) (n k : ℕ) (pos : ∀ l ≤ n, 0 < a l) (h : k ≤ n) :
    a n * product (ratio a) n k = a (n-k) := by
  induction k with
  | zero => simp [product]
  | succ k ih =>
    rw [product, ←mul_assoc, ih (by omega)]
    have e : n-k = n-(k+1)+1 := by omega
    rw [e, ratio, mul_div_cancel₀]
    exact (pos _ (by omega)).ne'

omit [IsStrictOrderedRing F] in
theorem equation (a b : ℕ → F) (N n : ℕ) (rec : Recurrence a b N) (h1 : b 1 = 1)
    (hn : n < N) (pos : ∀ l ≤ n, 0 < a l) :
    ((n : F)+1)*a (n+1) = a n * multiplier (ratio a) b N n := by
  rw [rec n hn, sum_range_succ', h1, one_mul, Nat.sub_zero, add_comm,
      multiplier, mul_add, mul_one, Finset.mul_sum]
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

theorem product_bound (R : ℕ → F) (n : ℕ) (T : F) (small : ∀ i ≤ n, |R i| ≤ T) (k : ℕ) :
    |product R n k| ≤ T^k := by
  induction k with
  | zero => simp [product, abs_of_pos (zero_lt_one (α := F))]
  | succ k ih =>
    rw [product, absProduct, pow_succ]
    exact mul_le_mul ih (small (n-k) (by omega)) (abs_nonneg _) ((abs_nonneg _).trans ih)

theorem product_change (R : ℕ → F) (n : ℕ) (T L : F)
    (small : ∀ i ≤ n, |R i| ≤ T)
    (step : ∀ i ≤ n, |R i - R (i-1)| ≤ L) (k : ℕ) :
    |R n * (product R n k - product R (n-1) k)| ≤ L*(k : F)*T^k := by
  have Rt := small n le_rfl
  have ht : 0 ≤ T := (abs_nonneg _).trans Rt
  have hl : 0 ≤ L := (abs_nonneg _).trans (step n le_rfl)
  induction k with
  | zero => simp [product, abs_of_pos (zero_lt_one (α := F))]
  | succ k ih =>
    rw [product,product]
    have id : R n * (product R n k * R (n-k) - product R (n-1) k * R (n-1-k)) =
        R n * (product R n k - product R (n-1) k) * R (n-k) +
        R n * product R (n-1) k * (R (n-k) - R (n-1-k)) := by ring
    have h := step (n-k) (by omega)
    rw [show n-k-1 = n-1-k by omega] at h
    rw [id]
    apply (abs_add_le _ _).trans
    rw [absProduct, absProduct (R n * product R (n-1) k), absProduct (R n) (product R (n-1) k)]
    have u := product_bound R (n-1) T (fun i h => small i (by omega)) k
    calc
      _ ≤ L*(k : F)*T^k*T + T*T^k*L := by
        apply add_le_add
        · exact mul_le_mul ih (small (n-k) (by omega)) (abs_nonneg _) ((abs_nonneg _).trans ih)
        · exact mul_le_mul (mul_le_mul Rt u (abs_nonneg _) ht) h (abs_nonneg _) (by positivity)
      _ = _ := by rw [Nat.cast_succ, pow_succ]; ring

theorem multiplier_floor (R b : ℕ → F) (N n : ℕ) (T : F)
    (small : ∀ i ≤ n, |R i| ≤ T) :
    1-cost b N T ≤ multiplier R b N n := by
  have h : |∑ i ∈ range (N-1), b (i+2)*product R n (i+1)| ≤ cost b N T := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    rw [absProduct]
    exact mul_le_mul_of_nonneg_left (product_bound _ _ _ small _) (abs_nonneg _)
  unfold multiplier
  linarith only [(abs_le.mp h).1]

theorem multiplier_change (R b : ℕ → F) (N n : ℕ) (T L : F)
    (small : ∀ i ≤ n, |R i| ≤ T)
    (step : ∀ i ≤ n, |R i - R (i-1)| ≤ L) :
    |R n * (multiplier R b N n - multiplier R b N (n-1))| ≤ L * slope b N T := by
  unfold multiplier slope
  rw [add_sub_add_left_eq_sub, ←sum_sub_distrib, mul_sum, mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [←mul_sub, mul_left_comm, absProduct]
  have h := mul_le_mul_of_nonneg_left (product_change R n T L small step (i+1)) (abs_nonneg (b (i+2)))
  rw [Nat.cast_succ] at h
  exact h.trans_eq (by ring)

/-- The induction invariant. Step sizes of the reciprocal ratios stay bounded
even when some of the logarithmic coefficients are negative. -/
structure Control (a : ℕ → F) (n : ℕ) (T L : F) : Prop where
  positive : ∀ i ≤ n, 0 < a i
  small : ∀ i ≤ n, |ratio a i| ≤ T
  steps : ∀ i ≤ n, |ratio a i - ratio a (i-1)| ≤ L
  increase : ∀ i < n, ratio a i < ratio a (i+1)

theorem normalized (a b : ℕ → F) (N n : ℕ) (rec : Recurrence a b N) (h1 : b 1 = 1)
    (hn : n ≤ N) (pos : ∀ l ≤ n, 0 < a l) :
    ratio a n * multiplier (ratio a) b N (n-1) = (n : F) := by
  cases n with
  | zero => simp [ratio]
  | succ k =>
    have h := equation a b N k rec h1 hn (fun i hi => pos i (by omega))
    apply mul_right_cancel₀ (pos (k+1) le_rfl).ne'
    rw [mul_right_comm,ratio,div_mul_cancel₀ _ (pos (k+1) le_rfl).ne', Nat.cast_succ,
        Nat.add_sub_cancel]
    exact h.symm

theorem control (a b : ℕ → F) (N : ℕ) (T L : F)
    (rec : Recurrence a b N) (h1 : b 1 = 1) (init : 0 < a 0)
    (ht : 0 ≤ T) (hl : 0 ≤ L) (floor : cost b N T < 1)
    (size : (N : F) ≤ T*(1-cost b N T))
    (margin : 1 ≤ L*(1-cost b N T-slope b N T))
    (strict : L*slope b N T < 1) :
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
    let B := multiplier R b N n
    let A := multiplier R b N (n-1)
    have floorB : 1 - cost b N T ≤ B := multiplier_floor R b N n T h.small
    have bp : 0 < B := by linarith only [floorB,floor]
    have eq : ((n:F)+1)*a (n+1) = a n * B := equation a b N n rec h1 hn h.positive
    have next : 0 < a (n+1) := by
      have hnpos : 0 < ((n:F)+1)*a (n+1) := eq.symm ▸ mul_pos (h.positive n le_rfl) bp
      exact pos_of_mul_pos_right hnpos (by positivity)
    have pos : ∀ i ≤ n+1, 0 < a i := by
      intro i hi
      rcases eq_or_lt_of_le hi with rfl|h'
      · exact next
      exact h.positive i (by omega)
    have old : R n * A = (n:F) := normalized a b N n rec h1 (by omega) h.positive
    have new : R (n+1)*B = ((n+1:ℕ):F) := normalized a b N (n+1) rec h1 hn pos
    have out : |R (n+1)| ≤ T := by
      have posR : 0 < R (n+1) := div_pos (h.positive n le_rfl) next
      rw [abs_of_pos posR]
      apply le_of_mul_le_mul_right _ bp
      rw [new]
      exact (Nat.cast_le.mpr hn).trans (size.trans (mul_le_mul_of_nonneg_left floorB ht))
    have change : |R n * (B-A)| ≤ L*slope b N T := multiplier_change R b N n T L h.small h.steps
    have transfer : (R (n+1)-R n)*B = 1 - R n * (B-A) := by
      rw [Nat.cast_succ] at new
      linarith only [new,old]
    have up : R n < R (n+1) := by
      have k : 0 < (R (n+1)-R n)*B := by
        rw [transfer]
        linarith only [(abs_le.mp change).2,strict]
      exact sub_pos.mp (pos_of_mul_pos_left k bp.le)
    have cap : R (n+1)-R n ≤ L := by
      apply le_of_mul_le_mul_right _ bp
      rw [transfer]
      have k := mul_le_mul_of_nonneg_left floorB hl
      linarith only [(abs_le.mp change).1,margin,k]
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

theorem Control.minor {a : ℕ → F} {N : ℕ} {T L : F} (h : Control a N T L)
    (n : ℕ) (hn : 0 < n) (ht : n < N) : a (n-1)*a (n+1) < a n * a n := by
  cases n with
  | zero => omega
  | succ k =>
    have step := h.increase (k+1) ht
    rw [ratio,ratio] at step
    exact (div_lt_div_iff₀ (h.positive _ (by omega)) (h.positive _ (by omega))).mp step

omit [IsStrictOrderedRing F] in
theorem split (b : ℕ → F) (N : ℕ) (T : F) :
    cost b N T + slope b N T = budget b N T := by
  unfold cost slope budget
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem cost_nonneg (b : ℕ → F) (N : ℕ) (T : F) (ht : 0 ≤ T) :
    0 ≤ cost b N T := by
  apply sum_nonneg
  intro i _
  exact mul_nonneg (abs_nonneg _) (pow_nonneg ht _)

theorem cost_le_slope (b : ℕ → F) (N : ℕ) (T : F) (ht : 0 ≤ T) :
    cost b N T ≤ slope b N T := by
  apply sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (abs_nonneg _) (by simp)) (pow_nonneg ht _)

/-- A budget less than 1/2 gives strict log-concavity. The radius only needs
to be 4N/3 because every summand in the budget has weight at least two. -/
theorem criterion (a b : ℕ → F) (N : ℕ) (T : F)
    (rec : Recurrence a b N) (h1 : b 1 = 1) (init : 0 < a 0)
    (ht : 0 ≤ T) (hsize : 4*(N:F) ≤ 3*T)
    (bound : 2*budget b N T < 1) : Control a N T 2 := by
  rw [←split] at bound
  have c := cost_nonneg b N T ht
  have d := cost_le_slope b N T ht
  have u : 4 * cost b N T ≤ 1 := by linarith only [bound,d]
  refine control a b N T 2 rec h1 init ht (by norm_num) ?_ ?_ ?_ ?_
  · linarith only [u]
  · linarith only [mul_le_mul_of_nonneg_left u ht,hsize]
  · linarith only [bound]
  · linarith only [bound,c]

theorem strictMinors (a b : ℕ → F) (N : ℕ)
    (rec : Recurrence a b N) (h1 : b 1 = 1) (init : 0 < a 0)
    (bound : 2*budget b N (2*N) < 1) :
    (∀ i ≤ N, 0 < a i) ∧
    (∀ i ≤ N, ratio a i ≤ 2*(i:F)) ∧
    (∀ i < N, ratio a i < ratio a (i+1)) ∧
    (∀ i, 0 < i → i < N → a (i-1)*a (i+1) < a i*a i) := by
  have h := criterion a b N (2*N) rec h1 init (by positivity)
    (by linarith only [Nat.cast_nonneg (α:=F) N]) bound
  refine ⟨h.positive,?_,h.increase,h.minor⟩
  intro i hi
  induction i with
  | zero => simp [ratio]
  | succ i ih =>
    have k := (abs_le.mp (h.steps (i+1) hi)).2
    rw [Nat.add_sub_cancel] at k
    rw [Nat.cast_succ]
    linarith only [k,ih (by omega)]

#print axioms equation
#print axioms product_change
#print axioms control
#print axioms Control.minor
#print axioms criterion
#print axioms strictMinors
end LogRatios

namespace LogRatios
open Finset
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

def rescale (c : F) (a : ℕ → F) : ℕ → F := fun i => c^i*a i

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem rescale_recurrence (a b : ℕ → F) (N : ℕ) (rec : Recurrence a b N) (c : F) :
    Recurrence (rescale c a) (rescale c b) N := by
  intro n hn
  unfold rescale
  rw [mul_left_comm, rec n hn, mul_sum]
  apply sum_congr rfl
  intro i hi
  have he : c^(n+1) = c^(i+1)*c^(n-i) := by
    rw [←pow_add, show i+1+(n-i) = n+1 by simp at hi; omega]
  rw [he]
  ring

theorem rescale_minor {a : ℕ → F} {c : F} (hc : 0 < c) (n : ℕ) (hn : 0 < n)
    (h : rescale c a (n-1)*rescale c a (n+1) < rescale c a n*rescale c a n) :
    a (n-1)*a (n+1) < a n*a n := by
  unfold rescale at h
  rw [mul_mul_mul_comm, mul_mul_mul_comm (c^n), ←pow_add, ←pow_add,
      show n-1+(n+1)=n+n by omega] at h
  exact lt_of_mul_lt_mul_left h (by positivity)

theorem scale_budget (b : ℕ → F) (N : ℕ) (T c : F) (hc : 0 < c) (normalize : c*b 1 = 1) :
    budget (rescale c b) N (T*b 1) = c * budget b N T := by
  unfold budget rescale
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [absProduct,abs_of_pos (pow_pos hc _),mul_pow]
  calc
    _ = (c*b 1)^(i+1) * (c*(|b (i+2)| * ((i:F)+2) * T^(i+1))) := by
      rw [mul_pow]
      ring
    _ = _ := by rw [normalize,one_pow,one_mul]

/-- The original recurrence need not have unit linear term. All error terms
use the original bⱼ and radius T. -/
theorem scaled (a b : ℕ → F) (N : ℕ) (T : F)
    (rec : Recurrence a b N) (h1 : 0 < b 1) (init : 0 < a 0)
    (ht : 0 ≤ T) (hsize : 4*(N:F) ≤ 3*T*b 1)
    (bound : 2 * budget b N T < b 1) :
    (∀ i ≤ N, 0 < a i) ∧
    (∀ i, 0 < i → i < N → a (i-1)*a (i+1) < a i*a i) := by
  let c := (b 1)⁻¹
  have hc : 0 < c := inv_pos.mpr h1
  have normalize : c*b 1 = 1 := inv_mul_cancel₀ h1.ne'
  have v : 2*budget (rescale c b) N (T*b 1) < 1 := by
    rw [scale_budget b N T c hc normalize, mul_left_comm]
    exact (mul_lt_mul_of_pos_left bound hc).trans_eq normalize
  have w := criterion (rescale c a) (rescale c b) N (T*b 1) (rescale_recurrence a b N rec c)
    (by simpa [rescale] using normalize) (by simpa [rescale] using init) (mul_nonneg ht h1.le)
    (by rw [←mul_assoc]; exact hsize) v
  exact ⟨fun i hi => pos_of_mul_pos_right (w.positive i hi) (pow_nonneg hc.le _),
    fun i hi hj => rescale_minor hc i hi (w.minor i hi hj)⟩

def edge (r s : ℕ) := 3*min r s / 320

theorem edge_size (r s : ℕ) (B : F) (h : (min r s : ℕ) ≤ 10*B) :
    4*(edge r s : F) ≤ 3*(1/8)*B := by
  have u : edge r s * 320 ≤ 3*min r s := Nat.div_mul_le_self _ _
  have v : (edge r s : F)*320 ≤ 3*((min r s : ℕ) : F) := by exact_mod_cast u
  linarith only [h,v]

theorem edge_minors (a b : ℕ → F) (r s : ℕ) (hr : 0 < r) (hs : 0 < s)
    (rec : Recurrence a b (edge r s)) (init : 0 < a 0)
    (linear : (min r s : ℕ) ≤ 10*b 1)
    (bound : 2 * budget b (edge r s) (1/8) < b 1) :
    (∀ i ≤ edge r s, 0 < a i) ∧
    (∀ i, 0 < i → i < edge r s → a (i-1)*a (i+1) < a i*a i) := by
  have hp : (0:F) < ((min r s : ℕ) : F) := Nat.cast_pos.mpr (lt_min hr hs)
  exact scaled a b _ (1/8) rec (by linarith only [hp,linear]) init (by positivity)
    (edge_size r s _ linear) bound

#print axioms rescale_recurrence
#print axioms scale_budget
#print axioms scaled
#print axioms edge_size
#print axioms edge_minors
end LogRatios

namespace LogRatios
open Finset
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

def quarterEdge (r s : ℕ) := 3*min r s / 160

theorem quarter_size (r s : ℕ) (B : F) (h : (min r s : ℕ) ≤ 10*B) :
    4*(quarterEdge r s : F) ≤ 3*(1/4)*B := by
  have u : quarterEdge r s * 160 ≤ 3*min r s := Nat.div_mul_le_self _ _
  have v : (quarterEdge r s : F)*160 ≤ 3*((min r s : ℕ) : F) := by exact_mod_cast u
  linarith only [h,v]

theorem quarter_minors (a b : ℕ → F) (r s : ℕ) (hr : 0 < r) (hs : 0 < s)
    (rec : Recurrence a b (quarterEdge r s)) (init : 0 < a 0)
    (linear : (min r s : ℕ) ≤ 10*b 1)
    (bound : 2 * budget b (quarterEdge r s) (1/4) < b 1) :
    (∀ i ≤ quarterEdge r s, 0 < a i) ∧
    (∀ i, 0 < i → i < quarterEdge r s → a (i-1)*a (i+1) < a i*a i) := by
  have hp : (0:F) < ((min r s : ℕ) : F) := Nat.cast_pos.mpr (lt_min hr hs)
  exact scaled a b _ (1/4) rec (by linarith only [hp,linear]) init (by positivity)
    (quarter_size r s _ linear) bound

#print axioms quarter_size
#print axioms quarter_minors

def plain (q : F) (n : ℕ) := ∑ i ∈ range n, q^i

def weighted (q : F) (n : ℕ) := ∑ i ∈ range n, ((i:F)+1)*q^i

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem telescope (q : F) (n : ℕ) : (1-q)*plain q n = 1-q^n := by
  unfold plain
  induction n with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ, mul_add, ih, pow_succ]
    ring

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem weighted_telescope (q : F) (n : ℕ) :
    (1-q)*weighted q n = plain q n - (n:F)*q^n := by
  unfold plain weighted
  induction n with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ, sum_range_succ, mul_add, ih, pow_succ, Nat.cast_succ]
    ring

theorem geometric_cost (b : ℕ → F) (N : ℕ) (T A q : F)
    (majorant : ∀ i, i+2 ≤ N → |b (i+2)| * T^(i+1) ≤ A*q^i)
    (ha : 0 ≤ A) (hq : 0 ≤ q) (h : q < 1) :
    (1-q)*cost b N T ≤ A := by
  have c : cost b N T ≤ A * plain q (N-1) := by
    unfold cost plain
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    exact majorant i (by simp at hi; omega)
  calc
    _ ≤ (1-q)*(A*plain q (N-1)) := mul_le_mul_of_nonneg_left c (by linarith only [h])
    _ = A*(1-q^(N-1)) := by rw [mul_left_comm,telescope]
    _ ≤ A := mul_le_of_le_one_right ha (by linarith only [pow_nonneg hq (N-1)])

theorem geometric_slope (b : ℕ → F) (N : ℕ) (T A q : F)
    (majorant : ∀ i, i+2 ≤ N → |b (i+2)| * T^(i+1) ≤ A*q^i)
    (ha : 0 ≤ A) (hq : 0 ≤ q) (h : q < 1) :
    (1-q)^2*slope b N T ≤ A := by
  have c : slope b N T ≤ A * weighted q (N-1) := by
    unfold slope weighted
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have d := mul_le_mul_of_nonneg_right (majorant i (by simp at hi; omega))
      (show 0 ≤ (i:F)+1 by positivity)
    rw [mul_right_comm] at d
    exact d.trans_eq (by ring)
  have u : (1-q)*weighted q (N-1) ≤ plain q (N-1) := by
    rw [weighted_telescope]
    exact sub_le_self _ (by positivity)
  have v : (1-q)^2*weighted q (N-1) ≤ 1 := by
    rw [pow_two,mul_assoc]
    apply (mul_le_mul_of_nonneg_left u (show 0 ≤ 1-q by linarith only [h])).trans
    rw [telescope]
    exact sub_le_self _ (pow_nonneg hq _)
  calc
    _ ≤ (1-q)^2*(A*weighted q (N-1)) := mul_le_mul_of_nonneg_left c (sq_nonneg _)
    _ ≤ A := by rw [mul_left_comm]; exact mul_le_of_le_one_right ha v

theorem geometric_budget (b : ℕ → F) (N : ℕ) (T A q : F)
    (majorant : ∀ i, i+2 ≤ N → |b (i+2)| * T^(i+1) ≤ A*q^i)
    (ha : 0 ≤ A) (hq : 0 ≤ q) (h : q < 1)
    (small : 2*A*(2-q)<(1-q)^2) :
    2*budget b N T < 1 := by
  have c := geometric_cost b N T A q majorant ha hq h
  have e := mul_le_mul_of_nonneg_left c (show 0 ≤ 1-q by linarith only [h])
  have d := geometric_slope b N T A q majorant ha hq h
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (1-q))
  rw [←split]
  linarith only [e,d,small]

theorem geometric_minors (a b : ℕ → F) (N : ℕ) (T A q c : F)
    (rec : Recurrence a b N) (hc : 0 < c) (normalize : c*b 1 = 1)
    (init : 0 < a 0) (ht : 0 ≤ T) (hsize : 4*(N:F) ≤ 3*T)
    (majorant : ∀ i, i+2 ≤ N → |c^(i+2)*b (i+2)| * T^(i+1) ≤ A*q^i)
    (ha : 0 ≤ A) (hq : 0 ≤ q) (h : q < 1)
    (small : 2*A*(2-q)<(1-q)^2) :
    ∀ i, 0 < i → i < N → a (i-1)*a (i+1) < a i*a i := by
  have v := geometric_budget (rescale c b) N T A q majorant ha hq h small
  have w := criterion (rescale c a) (rescale c b) N T (rescale_recurrence a b N rec c)
    (by simpa [rescale] using normalize) (by simpa [rescale] using init) ht hsize v
  exact fun i hi hj => rescale_minor hc i hi (w.minor i hi hj)

#print axioms geometric_cost
#print axioms geometric_slope
#print axioms geometric_budget
#print axioms geometric_minors
end LogRatios
