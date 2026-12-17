import RectCheck

namespace Valley.Rect
open Finset
set_option maxHeartbeats 2000000

theorem total_eq (f : ℕ → ℕ) (n : ℕ) : total f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,sum_range_succ]

def quickBinary : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | t+1, r, j =>
    (Nat.fast_choose r j - total (fun d => if 1<d ∧ r%d=0 ∧ j%d=0
        then (r/d)*quickBinary t (r/d) (j/d) else 0) (r+1))/r

theorem quickBinary_eq (t r j : ℕ) : quickBinary t r j = binaryCount t r j := by
  induction t generalizing r j with
  | zero => rfl
  | succ t ih =>
    have e : (repeats r j).erase 1 =
        (range (r+1)).filter (fun d => 1<d ∧ r%d=0 ∧ j%d=0) := by
      ext d
      simp only [repeats,mem_erase,mem_filter,Nat.dvd_iff_mod_eq_zero]
      constructor
      · rintro ⟨ne,h,pos,dr,dj⟩
        exact ⟨h,by omega,dr,dj⟩
      rintro ⟨h,pos,dr,dj⟩
      exact ⟨by omega,h,by omega,dr,dj⟩
    rw [quickBinary,binaryCount,total_eq,Nat.choose_eq_fast_choose,e,sum_filter]
    simp only [ih]

def quickTable (r : ℕ) :=
  (List.range (r+1)).map fun j => (j,quickBinary r r j +
    if r%2=0 ∧ j%4=2 then quickBinary (r/2) (r/2) (j/2) else 0)

theorem table_eq (r : ℕ) : table r = quickTable r := by
  simp only [table,exponent,quickTable,quickBinary_eq]

#print axioms table_eq
end Valley.Rect
