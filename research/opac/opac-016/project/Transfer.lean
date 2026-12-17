import Descending
namespace Transfer
open Finset OPAC016 CauchyProduct
set_option maxHeartbeats 1800000

def R (u : ZSeq) (i : ℤ) : ℚ := u i

theorem rnonneg {u : ZSeq} {d : ℤ} (h : Regular u d) (i : ℤ) : 0 ≤ R u i := by
  unfold R
  exact_mod_cast h.nn i

/-- At a putative failure, all inputs up to n-1 have a factor-nine rise.
This removes the square root entirely from the geometric estimate. -/
theorem below {u : ZSeq} {d n a : ℤ} (h : Regular u d)
    (ha : 12 ≤ a) (ab : 5*a ≤ 7*u 1) (hn : 4 ≤ n)
    (bad : 3*a^2*u (n-2) < 5*u n) :
    (∀ i : ℤ, i < n → 9*u (i-1) ≤ u i) ∧
    6*u (n-1) ≤ 7*u 1*u (n-2) := by
  have a0 := h.nn (n-2)
  have a1 := h.nn (n-1)
  have a2 := h.nn n
  have g := mul_le_mul_of_nonneg_right (show 144 ≤ a^2 by nlinarith) a0
  have w : 81*u (n-2) < u n := by linarith only [g,bad,a0]
  have nd : n ≤ d := by
    by_contra! p
    rw [(h.supp n).2 (by omega)] at w
    omega
  have p := (h.supp (n-2)).1 (by omega)
  have t := h.lc (n-1) (by omega)
  unfold Q at t
  rw [show n-1-1=n-2 by omega, show n-1+1=n by omega] at t
  have y : 9*u (n-2) ≤ u (n-1) := by
    by_contra! z
    have x := mul_self_le_mul_self a1 z.le
    have m := mul_lt_mul_of_pos_left w p
    linarith only [x,m,t]
  constructor
  · intro i hi
    by_cases c : i ≤ 0
    · rw [(h.supp (i-1)).2 (by omega),mul_zero]
      exact h.nn _
    by_cases e : i = 1
    · rw [e,sub_self,h.normalized]; omega
    by_cases e' : i=n-1
    · rwa [e',show n-1-1=n-2 by omega]
    have z := h.signs i (n-1) (by omega) (by omega)
    unfold minor at z
    rw [show n-1-1=n-2 by omega] at z
    have x := mul_le_mul_of_nonneg_left y (h.nn (i-1))
    apply le_of_mul_le_mul_right _ p
    linarith only [z,x]
  have z := h.signs 1 (n-1) (by omega) (by omega)
  unfold minor at z
  rw [show n-1-1=n-2 by omega,show (1:ℤ)-1=0 by omega,h.normalized,one_mul] at z
  have m := mul_nonneg (h.nn 1) a0
  linarith only [z,m]

/-- Finite tail bounds. The linearly weighted sum allows all factorizations
of a total shift, including the overcount by its size. -/
theorem geometric (x : ℕ → ℚ) (pos : ∀ j, 0 ≤ x j) (dec : ∀ j, 9*x (j+1) ≤ x j)
    (N : ℕ) :
    8*(∑ j ∈ range N, x (j+1)) ≤ x 0 ∧
    64*(∑ j ∈ range N, ((j:ℚ)+4)*x (j+1)) ≤ 33*x 0 := by
  constructor
  · calc
      _ ≤ ∑ j ∈ range N, (x j-x (j+1)) := by
        rw [mul_sum]
        exact sum_le_sum fun j _ => by linarith only [dec j]
      _ ≤ _ := by rw [sum_range_sub']; exact sub_le_self _ (pos _)
  let A := fun j : ℕ => (8*(j:ℚ)+33)*x j
  calc
    _ ≤ ∑ j ∈ range N, (A j-A (j+1)) := by
      rw [mul_sum]
      apply sum_le_sum
      intro j _
      have w := mul_le_mul_of_nonneg_left (dec j) (show 0 ≤ 8*(j:ℚ)+33 by positivity)
      unfold A
      push_cast
      linarith only [w]
    _ ≤ _ := by
      rw [sum_range_sub']
      have p : 0 ≤ A N := mul_nonneg (by positivity) (pos _)
      have y : A 0 = 33*x 0 := by simp [A]
      rw [y]; exact sub_le_self _ p

def lostTail (u : ZSeq) (n : ℤ) (N : ℕ) : ℚ :=
  ∑ j ∈ range N, R u (n-3-j)
def upTail (u : ZSeq) (n : ℤ) (N : ℕ) : ℚ :=
  ∑ j ∈ range N, ((j:ℚ)+4)*R u (n-3-j)
def downTail (u : ZSeq) (n : ℤ) (N : ℕ) : ℚ :=
  ∑ j ∈ range N, ((j:ℚ)+4)*R u (n-6-j)

theorem tails {u : ZSeq} {d n : ℤ} (h : Regular u d)
    (dec : ∀ i : ℤ, i < n → 9*u (i-1) ≤ u i) (N : ℕ) :
    8*lostTail u n N ≤ R u (n-2) ∧ 64*upTail u n N ≤ 33*R u (n-2) ∧
    1000*downTail u n N ≤ R u (n-2) := by
  have geo (m : ℤ) (t : m ≤ n-2) :
      8*lostTail u (m+2) N ≤ R u m ∧ 64*upTail u (m+2) N ≤ 33*R u m := by
    let x := fun j : ℕ => R u (m-j)
    have dx (j : ℕ) : 9*x (j+1) ≤ x j := by
      unfold x R
      rw [Nat.cast_succ,show m-((j:ℤ)+1)=m-j-1 by omega]
      exact_mod_cast dec (m-j) (by omega)
    have w := geometric x (fun j => rnonneg h _) dx N
    have eq (j : ℕ) : x (j+1) = R u (m+2-3-j) := by
      unfold x;rw [Nat.cast_succ];congr 1;omega
    have e0 : x 0 = R u m := by simp [x]
    simp only [eq,e0] at w
    exact w
  have z := geo (n-2) le_rfl
  rw [show n-2+2=n by omega] at z
  refine ⟨z.1,z.2,?_⟩
  have p := (geo (n-5) (by omega)).2
  unfold upTail at p
  rw [show n-5+2-3=n-6 by omega] at p
  have q : 729*R u (n-5) ≤ R u (n-2) := by
    have a := dec (n-2) (by omega)
    have b := dec (n-3) (by omega)
    have c := dec (n-4) (by omega)
    rw [show n-2-1=n-3 by omega] at a
    rw [show n-3-1=n-4 by omega] at b
    rw [show n-4-1=n-5 by omega] at c
    unfold R
    exact_mod_cast (show 729*u (n-5) ≤ u (n-2) by omega)
  unfold downTail
  linarith only [p,q,rnonneg h (n-5)]

/-- Rational mass inequalities after summing the transfer paths.
The exceptional pair in the raising error is j=2 and multiplicity one. -/
structure Totals (u : ZSeq) (n a : ℤ) (N : ℕ) where
  raised : ℚ
  lowered : ℚ
  lost : ℚ
  exceptional : ℚ
  up : ℚ
  source : R u n ≤ raised + lowered + lost
  discarded : lost ≤ 2*lostTail u n N
  rise : raised ≤ up + exceptional
  ordinary : 10*(a:ℚ)*up ≤ 47*(R u (n+1)+upTail u n N)
  special : 4*(u 1:ℚ)*exceptional ≤ 9*R u (n-1)
  fall : 25*lowered ≤ 7*(a:ℚ)^2*(R u (n-2)+downTail u n N)

theorem totalBudget {u : ZSeq} {n a d : ℤ} {N : ℕ} (h : Regular u d)
    (ha : 12 ≤ a) (ab : 5*a ≤ 7*u 1) (hn : 4 ≤ n)
    (bad : 3*a^2*u (n-2) < 5*u n) (t : Totals u n a N) :
    5*a^2*u n ≤ 30*a*u (n+1)+3*a^4*u (n-2) := by
  obtain ⟨dec,adj⟩ := below h ha ab hn bad
  obtain ⟨d0,d1,d2⟩ := tails h dec N
  have p : (12:ℚ) ≤ a := by exact_mod_cast ha
  have q : (0:ℚ) < a := by linarith
  have b : (0:ℚ) < u 1 := by exact_mod_cast (show 0 < u 1 by omega)
  have w := rnonneg h (n-2)
  have first : 6*R u (n-1) ≤ 7*(u 1:ℚ)*R u (n-2) := by unfold R; exact_mod_cast adj
  have ex : t.exceptional ≤ 3*R u (n-2) := by
    apply le_of_mul_le_mul_left _ b
    linarith only [first,t.special,mul_nonneg b.le w]
  have up : (a:ℚ)*t.up ≤ 6*R u (n+1) + a*R u (n-2) := by
    have m := mul_le_mul_of_nonneg_right p w
    linarith only [m,t.ordinary,d1,w,rnonneg h (n+1)]
  have down : 3*t.lowered ≤ (a:ℚ)^2*R u (n-2) := by
    have y := mul_le_mul_of_nonneg_left d2 (sq_nonneg (a:ℚ))
    linarith only [y,t.fall,mul_nonneg (sq_nonneg (a:ℚ)) w]
  have lost : t.lost ≤ R u (n-2) := by linarith only [t.discarded,d0,w]
  have bound : R u n ≤ t.up + t.lowered + 4*R u (n-2) := by
    linarith only [t.source,t.rise,ex,lost]
  have extra : 100*((a:ℚ)^2)*R u (n-2) ≤ (a:ℚ)^4*R u (n-2) := by
    have x := mul_le_mul_of_nonneg_right (show 100 ≤ (a:ℚ)^2 by nlinarith only [p])
      (mul_nonneg (sq_nonneg (a:ℚ)) w)
    linarith only [x]
  have m := mul_le_mul_of_nonneg_left bound (sq_nonneg (a:ℚ))
  have y := mul_le_mul_of_nonneg_left up q.le
  have z := mul_le_mul_of_nonneg_left down (sq_nonneg (a:ℚ))
  have result : 5*(a:ℚ)^2 * R u n ≤ 30*(a:ℚ)*R u (n+1) + 3*(a:ℚ)^4*R u (n-2) := by
    linarith only [m,y,z,extra,mul_nonneg (sq_nonneg (a:ℚ)) w]
  unfold R at result
  exact_mod_cast result

/-- Nonnegative factorization by 1+x gives the adjacent comparison. -/
theorem adjacent {u f : ZSeq} (eq : ∀ j, u j = f j + f (j-1))
    (nn : ∀ j, 0 ≤ f j) (n : ℤ) :
    u n ≤ u (n+1)+u (n-1) := by
  rw [eq,eq,eq,show n+1-1=n by omega]
  have := nn (n+1)
  have := nn (n-1-1)
  omega

structure Entry (u : ZSeq) (d : ℤ) : Prop extends Regular u d where
  headTwo : u 1 * u 1 ≤ u 2
  headThree : u 1*u 2 ≤ 3*u 3
  headFour : u 1*u 3 ≤ 3*u 4
  factor : ∃ f : ZSeq, (∀ j, u j = f j + f (j-1)) ∧ (∀ j, 0 ≤ f j)

theorem Entry.short {u : ZSeq} {d : ℤ} (h : Entry u d)
    (n : ℤ) (l : 0 ≤ n) (r : n ≤ 3) : u 1 * u n ≤ 3*u (n+1) := by
  rcases show n=0 ∨ n=1 ∨ n=2 ∨ n=3 by omega with z|z|z|z <;> subst n
  · rw [h.normalized,mul_one,zero_add]
    have := h.first; omega
  · have := h.headTwo; have := h.nn 2
    rw [show (1:ℤ)+1=2 by omega]; omega
  · exact h.headThree
  exact h.headFour

theorem Entry.atom {u : ZSeq} {d : ℤ} (h : Entry u d)
    (budget : ∀ a, 12 ≤ a → 5*a ≤ 7*u 1 → ∀ n, 4 ≤ n → n ≤ d →
      3*a^2*u (n-2) < 5*u n → ∃ N, Nonempty (Totals u n a N)) : Atom u d := by
  obtain ⟨f,eq,nn⟩ := h.factor
  refine ⟨h.toRegular,?_,h.short,adjacent eq nn,?_⟩
  · rw [h.coeffs.2.1]
    exact sub_nonneg.mpr h.headTwo
  intro a ha ab n
  have m := mul_nonneg (show 0 ≤ 30*a by omega) (h.nn (n+1))
  have z := mul_nonneg (show 0 ≤ 3*a^4 by positivity) (h.nn (n-2))
  by_cases good : 5*u n ≤ 3*a^2*u (n-2)
  · have t := mul_le_mul_of_nonneg_left good (sq_nonneg a)
    linarith only [t,m]
  have p : 0 < u n := by
    have y := mul_nonneg (show 0 ≤ 3*a^2 by positivity) (h.nn (n-2))
    omega
  have pos : 0 ≤ n ∧ n ≤ d := by
    by_contra! a
    have := (h.supp n).2 (by omega)
    omega
  by_cases low : n ≤ 3
  · have t := mul_le_mul_of_nonneg_right ab p.le
    have j := h.short n pos.1 low
    have w := mul_le_mul_of_nonneg_left (show a*u n ≤ 6*u (n+1) by
        linarith only [t,j,h.nn (n+1)]) (show 0 ≤ a by omega)
    linarith only [w,z]
  obtain ⟨N,⟨t⟩⟩ := budget a ha ab n (by omega) pos.2 (by omega)
  exact totalBudget h.toRegular ha ab (by omega) (by omega) t

#print axioms below
#print axioms geometric
#print axioms tails
#print axioms totalBudget
#print axioms Entry.atom
end Transfer
