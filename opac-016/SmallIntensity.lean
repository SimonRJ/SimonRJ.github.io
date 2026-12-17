import Margin
import LogRatios

/-! Error from replacing the two count weights by one in the bounded-intensity
branch. The coefficient array counts selections by cost and number of labels.
The last theorem works with the exact positive integer margin of the limit. -/
namespace SmallIntensity
open Finset
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem countStep (q : ℕ → F) (ε : F) (e : 0 ≤ ε)
    (base : q 0 = 1) (l : ℕ)
    (step : ∀ j < l, (1-ε)*q j ≤ q (j+1) ∧ q (j+1) ≤ q j) :
    |q l - 1| ≤ (l:F)*ε := by
  induction l with
  | zero => simp [base]
  | succ n ih =>
    have h := abs_le.mp (ih (fun j hj => step j (by omega)))
    have upper : ∀ j ≤ n+1, q j ≤ 1 := by
      intro j b
      induction j with
      | zero => exact base.le
      | succ j hj => exact (step j b).2.trans (hj (by omega))
    rw [abs_le,Nat.cast_succ]
    constructor
    · linarith only [h.1, (step n (by omega)).1,
        mul_le_mul_of_nonneg_left (upper n (by omega)) e]
    · have z : 0 ≤ ((n:F)+1)*ε := by positivity
      linarith only [z, upper (n+1) le_rfl]

def total (B : ℕ → ℕ → F) (i : ℕ) := ∑ l ∈ range (i+1), B i l
def weighted (B : ℕ → ℕ → F) (w : ℕ → F) (i : ℕ) :=
  ∑ l ∈ range (i+1), B i l * w l

theorem term (B : ℕ → ℕ → F) (w : ℕ → F) (i : ℕ) (T ε : F)
    (e : 0 ≤ ε) (nn : ∀ l ≤ i, 0 ≤ B i l)
    (cap : total B i ≤ T) (close : ∀ l ≤ i, |w l-1| ≤ ε) :
    |weighted B w i - total B i| ≤ T * ε := by
  unfold weighted total
  rw [←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right cap e)
  unfold total
  rw [sum_mul]
  apply sum_le_sum
  intro l hl
  have p := Nat.le_of_lt_succ (mem_range.mp hl)
  rw [show B i l*w l-B i l = B i l*(w l-1) by ring,abs_le]
  obtain ⟨lo,hi⟩ := abs_le.mp (close l p)
  constructor
  · rw [←mul_neg]
    exact mul_le_mul_of_nonneg_left lo (nn l p)
  exact mul_le_mul_of_nonneg_left hi (nn l p)

/-- Dividing the sum of the two weighted rows by 1+x. -/
def hook (B : ℕ → ℕ → F) (w v : ℕ → F) : ℕ → F
  | 0 => weighted B w 0
  | i+1 => weighted B w (i+1) + weighted B v i - hook B w v i

structure Bounds (B : ℕ → ℕ → F) (w v : ℕ → F) (T ε : F) (N : ℕ) : Prop where
  tn : 0 ≤ T
  en : 0 ≤ ε
  nn : ∀ i ≤ N, ∀ l ≤ i, 0 ≤ B i l
  cap : ∀ i ≤ N, total B i ≤ T
  first : ∀ l ≤ N, |w l - 1| ≤ ε
  second : ∀ l ≤ N, |v l - 1| ≤ ε

variable {B : ℕ → ℕ → F} {w v : ℕ → F} {T ε : F} {N : ℕ}
theorem Bounds.prefix (h : Bounds B w v T ε N) (i : ℕ) (hi : i ≤ N) :
    |hook B w v i - total B i| ≤ (2*(i:F)+1)*T*ε := by
  have a := term B w i T ε h.en (h.nn _ hi) (h.cap _ hi)
    (fun l hl => h.first _ (hl.trans hi))
  induction i with
  | zero => simpa [hook] using a
  | succ j ih =>
    have b : j ≤ N := by omega
    have u := term B v j T ε h.en (h.nn _ b) (h.cap _ b)
      (fun l hl => h.second _ (hl.trans b))
    have z := ih b (term B w j T ε h.en (h.nn _ b) (h.cap _ b)
      (fun l hl => h.first _ (hl.trans b)))
    rw [hook,abs_le,Nat.cast_succ]
    constructor <;> linarith only [abs_le.mp a,abs_le.mp u,abs_le.mp z]

theorem Bounds.minor (h : Bounds B w v T ε N) (k : ℕ) (_hk : 1 ≤ k) (kn : k+1 ≤ N)
    (δ : F) (err : (2*(N:F)+1)*T*ε ≤ δ) (tiny : δ ≤ T)
    (budget : 8*T*δ < 1)
    (strict : 1 ≤ total B k*total B k - total B (k-1)*total B (k+1)) :
    hook B w v (k-1)*hook B w v (k+1) < hook B w v k*hook B w v k := by
  have p : ∀ i ≤ N, |hook B w v i - total B i| ≤ δ := by
    intro i hi
    have c : (i:F) ≤ (N:F) := by exact_mod_cast hi
    exact (h.prefix i hi).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show 2*(i:F)+1 ≤ 2*(N:F)+1 by linarith) h.tn)
      h.en).trans err)
  have b : ∀ i ≤ N, |total B i| ≤ T := by
    intro i hi
    have u : 0 ≤ total B i := sum_nonneg fun l hl =>
      h.nn i hi l (Nat.le_of_lt_succ (mem_range.mp hl))
    rw [abs_of_nonneg u]
    exact h.cap i hi
  have a : ∀ i ≤ N, |hook B w v i| ≤ 2*T := by
    intro i hi
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (p i hi),abs_le.mp (b i hi),tiny]
  have d := h.tn
  have q := Effective.transfer (total B (k-1)) (total B k) (total B (k+1))
    (hook B w v (k-1)) (hook B w v k) (hook B w v k) (hook B w v (k+1))
    (2*T) δ (a k (by omega)) (by linarith only [b k (by omega),d])
    (a _ (by omega)) (by linarith only [b _ kn,d]) (p k (by omega)) (p k (by omega))
    (p _ (by omega)) (p _ kn) (by linarith only [budget,strict])
  exact sub_pos.mp q

#print axioms countStep
#print axioms term
#print axioms Bounds.prefix
#print axioms Bounds.minor
end SmallIntensity
