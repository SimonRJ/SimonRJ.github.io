import PackedRect
import OriginalCut

/-! Executable test for the original rows and the two rectangular inequalities. -/
namespace Valley.Rect
open Finset Through32 AllBands
set_option maxHeartbeats 2000000
variable {r s p : ℕ} {L : List (ℕ × ℕ)}

/-- Triangular division by 1+x. The subtractions are exact on genuine rows. -/
def hook (B x : ℕ) : ℕ → ℕ
  | 0 => x % B
  | k+1 => digit B x (k+1) - hook B x k

def values (r s : ℕ) (L : List (ℕ × ℕ)) := hook (radix r s) (packed r s L)
def counts (r s : ℕ) (L : List (ℕ × ℕ)) := digit (radix r s) (packed r s L)

theorem area (hr : 0<r) (hs : 0<s) : r*s = r*s-1+1 :=
  (Nat.sub_add_cancel (Nat.mul_pos hr hs)).symm

theorem values_eq (hr : 0<r) (hs : 0<s) (hL : table r = L) (k : ℕ) :
    rectangle r s k = values r s L k := by
  subst L
  change hookRow (r*s-1) (shape r s) k = _
  unfold values
  induction k with
  | zero =>
    rw [←signed_zero,raw_digit hr hs (area hr hs),hook]
    simp [digit]
  | succ k ih =>
    have h := signed_succ (r*s-1) (shape r s) k
    rw [raw_digit hr hs (area hr hs),ih] at h
    have t := (hook_bounds (r*s-1) (shape r s) (k+1)).1
    rw [hook]
    omega

theorem counts_eq (hr : 0<r) (hs : 0<s) (hL : table r = L) (k : ℕ) :
    signedRow (r*s-1) (shape r s) k = counts r s L k := by
  subst L
  exact raw_digit hr hs (area hr hs) k

theorem outside (r s i : ℕ) (hi : r*s ≤ i) (hr : 0<r) (hs : 0<s) :
    rectangle r s i = 0 := by
  have t := hook_bounds (r*s-1) (shape r s) i
  have : 0 < r*s := Nat.mul_pos hr hs
  rw [Nat.choose_eq_zero_of_lt (by omega)] at t
  change hookRow (r*s-1) (shape r s) i = 0
  omega

def checkLC (f : ℕ → ℕ) (n : ℕ) :=
  (List.range n).all fun k => decide (f k * f (k+2) ≤ f (k+1) * f (k+1))

/-- Checking log-concavity of every raw minor. This can fail at the right end
for odd lengths, for which the hook test below has its own endpoint. -/
def checkRaw (r s : ℕ) (L : List (ℕ × ℕ)) := checkLC (counts r s L) (r*s)

theorem raw_LC (hr : 0<r) (hs : 0<s) (hL : table r = L)
    (ok : checkRaw r s L = true) (k : ℕ) :
    let f := signedRow (r*s-1) (shape r s)
    f k * f (k+2) ≤ f (k+1) * f (k+1) := by
  dsimp only
  by_cases h : k < r*s
  · have a := List.all_eq_true.mp ok k (List.mem_range.mpr h)
    simp only [decide_eq_true_eq] at a
    rw [counts_eq hr hs hL,counts_eq hr hs hL,counts_eq hr hs hL]
    exact_mod_cast a
  have z (i : ℕ) (hi : r*s ≤ i) : signedRow (r*s-1) (shape r s) (i+1)=0 := by
    rw [signed_succ]
    change rectangle r s (i+1)+rectangle r s i=0
    rw [outside _ _ _ (by omega) hr hs,outside _ _ _ hi hr hs,add_zero]
  rw [z (k+1) (by omega),z k (by omega),mul_zero,mul_zero]

def check (r s p : ℕ) (L : List (ℕ × ℕ)) :=
  let f := values r s L
  (List.range (r*s)).all fun k =>
    let i := k+1
    let a := f k
    let b := f i
    let c := f (i+1)
    decide ((k < p → a ≤ b) ∧ (p ≤ k → b ≤ a) ∧
      (2*s ≤ i → i + rightStart r s < r*s → a*c ≤ b*b) ∧
      (r*s ≤ 2*i+s → 2*i ≤ r*s+s → a*c < b*b))

structure Verified (r s : ℕ) : Prop where
  unimodal : Band.Unimodal (rectangle r s)
  required : Required rectangle r s
  central : Central rectangle r s

theorem verified (hr : 2≤r) (hs : 0<s) (hL : table r = L)
    (ok : check r s p L = true) : Verified r s := by
  have hp : 0<r := by omega
  let f := rectangle r s
  have step (k : ℕ) (hk : k<r*s) :
      (k < p → f k ≤ f (k+1)) ∧ (p ≤ k → f (k+1) ≤ f k) ∧
      (2*s ≤ k+1 → k+1 + rightStart r s < r*s → f k*f (k+2) ≤ f (k+1)*f (k+1)) ∧
      (r*s ≤ 2*(k+1)+s → 2*(k+1) ≤ r*s+s → f k*f (k+2) < f (k+1)*f (k+1)) := by
    have a := List.all_eq_true.mp ok k (List.mem_range.mpr hk)
    simp only [decide_eq_true_eq] at a
    unfold f
    simp only [values_eq hp hs hL]
    exact_mod_cast a
  refine ⟨⟨p,?_,?_⟩,?_,?_⟩
  · intro k hk
    by_cases h : k<r*s
    · exact (step k h).1 hk
    rw [outside _ _ _ (by omega) hp hs,outside _ _ _ (by omega) hp hs]
  · intro k hk
    by_cases h : k<r*s
    · exact (step k h).2.1 hk
    rw [outside _ _ _ (by omega) hp hs,outside _ _ _ (by omega) hp hs]
  · intro i lo hi
    cases i with
    | zero => omega
    | succ k => exact (step k (by omega)).2.2.1 lo hi
  · intro i lo hi
    have b : 2*s ≤ r*s := Nat.mul_le_mul_right _ hr
    cases i with
    | zero => omega
    | succ k => exact (step k (by omega)).2.2.2 lo hi

#print axioms values_eq
#print axioms raw_LC
#print axioms verified
end Valley.Rect
