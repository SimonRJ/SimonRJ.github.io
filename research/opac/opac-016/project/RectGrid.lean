import QuickTable

/-!
A finite, kernel-checked sample straddling the first long lengths. Every theorem
uses the original permutation counts. Both midpoint candidates
are allowed, and the check must verify an actual peak.
-/
namespace Valley.Rect
set_option maxHeartbeats 70000000
set_option maxRecDepth 30000

def sample (r s : ℕ) :=
  let L := quickTable r
  (check r s ((r*s-1)/2) L || check r s (r*s/2) L) &&
    (if r%2=0 then checkRaw r s L else true)

def stripe (r : ℕ) := (List.range 7).all fun a => sample r (a+2)

structure Certified (r s : ℕ) : Prop extends Verified r s where
  raw : r%2=0 → ∀ k : ℕ,
    let f := signedRow (r*s-1) (shape r s)
    f k * f (k+2) ≤ f (k+1) * f (k+1)

theorem sample_sound {r s : ℕ} (hr : 2≤r) (hs : 0<s) (h : sample r s=true) :
    Certified r s := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨?_,?_⟩
  · rcases Bool.or_eq_true_iff.mp a with h|h
    · exact verified hr hs (table_eq r) h
    exact verified hr hs (table_eq r) h
  intro e
  apply raw_LC (by omega) hs (table_eq r)
  simpa only [if_pos e] using b

theorem stripe16 : stripe 16 = true := by decide +kernel
theorem stripe17 : stripe 17 = true := by decide +kernel
theorem stripe18 : stripe 18 = true := by decide +kernel
theorem stripe19 : stripe 19 = true := by decide +kernel
theorem stripe20 : stripe 20 = true := by decide +kernel
theorem stripe21 : stripe 21 = true := by decide +kernel
theorem stripe22 : stripe 22 = true := by decide +kernel
theorem stripe23 : stripe 23 = true := by decide +kernel
theorem stripe24 : stripe 24 = true := by decide +kernel

theorem grid (r s : ℕ) (hr : 16 ≤ r) (hr' : r ≤ 24) (hs : 2 ≤ s) (hs' : s ≤ 8) :
    Certified r s := by
  have h : stripe r = true := by
    have disj : r=16 ∨ r=17 ∨ r=18 ∨ r=19 ∨ r=20 ∨ r=21 ∨ r=22 ∨ r=23 ∨ r=24 := by omega
    rcases disj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact stripe16
    · exact stripe17
    · exact stripe18
    · exact stripe19
    · exact stripe20
    · exact stripe21
    · exact stripe22
    · exact stripe23
    · exact stripe24
  apply sample_sound (by omega) (by omega)
  have x := List.all_eq_true.mp h (s-2) (List.mem_range.mpr (by omega))
  rwa [Nat.sub_add_cancel hs] at x

#print axioms grid
end Valley.Rect
