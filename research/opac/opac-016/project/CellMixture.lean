import TailProof

/-! Layer-cake representation for a finite unimodal row on equal cells.
The coefficient U i is the whole probability of cell [x i, x (i+1)].
Its two one-sided boundary densities, smoothed moments and upper tails
are all computed from the same finite mixture. -/
namespace TailData
open Finset TailDrop
set_option maxHeartbeats 600000
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

def prior (U : ℕ → F) : ℕ → F
  | 0 => 0
  | n+1 => U n

def layer (U x : ℕ → F) (m h : F) (i : ℕ) : F :=
  (prior U i-U i)*(x i-m)/h

def tail (U : ℕ → F) (N k : ℕ) : F :=
  ∑ i ∈ range N, if k ≤ i then U i else 0

def smooth (U x : ℕ → F) (N j : ℕ) : F :=
  avg (range N) U (fun i => intervalMoment (x i) (x (i+1)) j)

variable {U x : ℕ → F} {N : ℕ} {m h : F}

theorem layer_sign (rise : ∀ i ≤ N, x i < m → prior U i ≤ U i)
    (fall : ∀ i ≤ N, m < x i → U i ≤ prior U i)
    (pos : 0 < h) : ∀ i ∈ range (N+1), 0 ≤ layer U x m h i := by
  intro i hi
  have hn := Nat.lt_succ_iff.mp (mem_range.mp hi)
  apply div_nonneg _ pos.le
  rcases lt_trichotomy (x i) m with l | e | u
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (rise i hn l)) (sub_nonpos.mpr l.le)
  · simp [e]
  · exact mul_nonneg (sub_nonneg.mpr (fall i hn u)) (sub_nonneg.mpr u.le)

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem summation (U B : ℕ → F) (end0 : U N = 0) :
    ∑ i ∈ range (N+1), (prior U i-U i)*B i =
    ∑ i ∈ range N, U i*(B (i+1)-B i) := by
  simp_rw [sub_mul,mul_sub]
  rw [sum_sub_distrib,sum_sub_distrib,sum_range_succ' (fun i => prior U i * B i),
    sum_range_succ (fun i => U i * B i)]
  simp [prior,end0]

omit [IsStrictOrderedRing F] in
theorem layer_sum (end0 : U N = 0) (pos : 0 < h) (A B : ℕ → F)
    (rel : ∀ i, (x i-m)*A i = B i) :
    h * avg (range (N+1)) (layer U x m h) A =
    ∑ i ∈ range N, U i*(B (i+1)-B i) := by
  rw [← summation U B end0, avg, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [layer,← mul_assoc,mul_div_cancel₀ _ pos.ne',mul_assoc,rel]

theorem positions (pos : 0 < h) (step : ∀ i, x (i+1)-x i = h) : StrictMono x := by
  apply strictMono_nat_of_lt_succ
  intro i
  exact sub_pos.mp ((step i).symm ▸ pos)

theorem primitive_div (j : ℕ) (l y : F) :
    (y-l)*intervalMoment l y j = (y^(j+1)-l^(j+1))/((j:F)+1) := by
  apply (eq_div_iff (by positivity : (j:F)+1 ≠ 0)).mpr
  rw [← uniform l y j]
  ring

theorem layer_moments (end0 : U N = 0) (pos : 0 < h)
    (step : ∀ i, x (i+1)-x i = h) (m : F) (j : ℕ) :
    moments (range (N+1)) (layer U x m h) x m j = smooth U x N j := by
  apply mul_left_cancel₀ pos.ne'
  unfold moments smooth
  rw [layer_sum end0 pos _ (fun i => (x i^(j+1)-m^(j+1))/((j:F)+1))
    (fun i => primitive_div j m (x i)),avg,mul_sum]
  apply sum_congr rfl
  intro i _
  have u := primitive_div j (x i) (x (i+1))
  rw [step] at u
  rw [mul_left_comm h,u]
  ring

theorem layer_tail (end0 : U N = 0) (pos : 0 < h)
    (step : ∀ i, x (i+1)-x i = h) {k : ℕ} (right : m ≤ x k) :
    avg (range (N+1)) (layer U x m h) (fun i => tailTerm m (x k) (x i)) =
    tail U N k := by
  have mono := positions pos step
  have rel : ∀ i, (x i-m)*tailTerm m (x k) (x i) = max (x i-x k) 0 := by
    intro i
    by_cases e : x i = m
    · rw [e,max_eq_right (sub_nonpos.mpr right),sub_self,zero_mul]
    rw [tailTerm,mul_div_cancel₀ _ (sub_ne_zero.mpr e)]
  apply mul_left_cancel₀ pos.ne'
  rw [layer_sum end0 pos _ _ rel, tail,mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases t : k ≤ i
  · rw [if_pos t,max_eq_left (sub_nonneg.mpr (mono.monotone (t.trans (Nat.le_succ _)))),
      max_eq_left (sub_nonneg.mpr (mono.monotone t)), sub_sub_sub_cancel_right, step,mul_comm]
  · have e : i+1 ≤ k := by omega
    rw [if_neg t,max_eq_right (sub_nonpos.mpr (mono.monotone e)),
      max_eq_right (sub_nonpos.mpr (mono.monotone (Nat.le_of_succ_le e)))]
    simp

theorem layer_open (end0 : U N = 0) (pos : 0 < h)
    (step : ∀ i, x (i+1)-x i = h) {k : ℕ} (right : m ≤ x k) (hk : k < N) :
    h * avg (range (N+1)) (layer U x m h) (fun i => openCell m (x k) (x i)) =
    U k := by
  have mono := positions pos step
  have rel : ∀ i, (x i-m)*openCell m (x k) (x i) = if k < i then 1 else 0 := by
    intro i
    simp only [openCell,mono.lt_iff_lt]
    by_cases t : k < i
    · rw [if_pos t,if_pos t,mul_inv_cancel₀ (sub_ne_zero.mpr (right.trans_lt (mono t)).ne')]
    rw [if_neg t,if_neg t,mul_zero]
  rw [layer_sum end0 pos _ _ rel, sum_eq_single_of_mem k (mem_range.mpr hk)]
  · simp
  intro i _ e
  rcases lt_or_gt_of_ne e with l | u
  · rw [if_neg (by omega : ¬k < i+1),if_neg (by omega : ¬k < i),sub_self,mul_zero]
  rw [if_pos (by omega : k < i+1),if_pos u,sub_self,mul_zero]

theorem layer_closed (end0 : U N = 0) (pos : 0 < h)
    (step : ∀ i, x (i+1)-x i = h) {k : ℕ} (right : m ≤ x k) (hk : k < N) :
    h * avg (range (N+1)) (layer U x m h) (fun i => closedCell m (x (k+1)) (x i)) =
    U k := by
  have mono := positions pos step
  have e : (fun i => closedCell m (x (k+1)) (x i)) = (fun i => openCell m (x k) (x i)) := by
    funext i
    simp only [closedCell,openCell,mono.lt_iff_lt,mono.le_iff_le]
    rfl
  rw [e,layer_open end0 pos step right hk]

#print axioms layer_sign
#print axioms layer_moments
#print axioms layer_open
#print axioms layer_closed
#print axioms layer_tail
end TailData
