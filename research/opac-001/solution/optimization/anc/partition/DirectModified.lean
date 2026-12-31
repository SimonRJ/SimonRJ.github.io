import DirectMain

/-!
Residue transfer in "OPAC-001 – Dyson rank cycles, sharp jump bounds and crank symmetries".
The result here is cyclic equidistribution of Stanton's modified rank.
Coefficientwise positivity in OPAC-002 is a separate assertion.
-/
namespace OPAC.DirectModified
open Port Port.Direct

variable {n : Nat} {s : Bool}

-- The second test recognises a column as the transpose of a row.
def M (n : Nat) (x : Shape) : Int :=
  if x = [n] then (n : Int) - 2
  else if conjugate x = [n] then 2 - (n : Int)
  else rank x

def exchange (x : Part n) : Part n :=
  if x.val = [n] ∨ (transpose x).val = [n] then transpose x else x

theorem twiceJ (x : Part n) : transpose (transpose x) = x :=
  Subtype.ext (conjugation x.val x.property.1).2.2.2

theorem commutes (x : Part n) : exchange (transpose x) = transpose (exchange x) := by
  unfold exchange
  rw [twiceJ]
  split <;> split <;> first | rfl | exact (twiceJ _).symm | grind

theorem twice (x : Part n) : exchange (exchange x) = x := by
  by_cases e : x.val = [n] ∨ (transpose x).val = [n]
  · have w : exchange x = transpose x := ite_eq_left e
    rw [w, commutes, w, twiceJ]
  · have w : exchange x = x := ite_eq_right e
    rw [w, w]

def modRank (p : Nat) (x : Part n) := (M n x.val % (p : Int)).toNat

theorem transport (h : good s n) (x : Part n) :
    modRank (modN s) x = rankMod (modN s) (exchange x).val := by
  have neg : rank (transpose x).val = -rank x.val := (conjugation _ x.property.1).2.1
  have row : rank [n] = (n : Int) - 1 := rfl
  unfold modRank rankMod exchange M
  change ((if x.val = [n] then (n:Int)-2 else if (transpose x).val = [n] then 2-(n:Int)
     else rank x.val) % (modN s : Int)).toNat = _
  by_cases a : x.val = [n]
  · rw [ite_eq_left a, ite_eq_left (Or.inl a), neg, a, row]
    cases s <;> simp [good, modN] at * <;> omega
  rw [ite_eq_right a]
  by_cases b : (transpose x).val = [n]
  · rw [ite_eq_left b, ite_eq_left (Or.inr b), b, row]
    cases s <;> simp [good, modN] at * <;> omega
  rw [ite_eq_right b, ite_eq_right (not_or_intro a b)]

def step (s : Bool) (n : Nat) (h : good s n) (x : Part n) :=
  exchange ((system s n h).turn (exchange x))

def run (g : Part n → Part n) (x : Part n) : Nat → Part n
| 0 => x
| i+1 => g (run g x i)

theorem run_eq (h : good s n) (x : Part n) (k : Nat) :
    run (step s n h) x k = exchange ((system s n h).run (exchange x) k) := by
  induction k with
  | zero => rw [run, Frame.run, twice]
  | succ k ih => rw [run, ih, step, twice, Frame.run]

def Laws (p n : Nat) (g : Part n → Part n) :=
  ∀ x : Part n,
    (∀ k : Nat, modRank p (run g x k) = (modRank p x + k) % p) ∧
    run g x p = x ∧ (∀ k, 0 < k → k < p → run g x k ≠ x) ∧
    g (run g x (p-1)) = x ∧ run g (g x) (p-1) = x ∧
    g (transpose (g x)) = transpose x

theorem cycles (s : Bool) (n : Nat) (h : good s n) :
    Laws (modN s) n (step s n h) := by
  intro x
  obtain ⟨⟨e,u⟩,r,⟨v,w⟩,j⟩ := allCycles s n h (exchange x)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    rw [run_eq, transport h, twice, transport h x]
    exact r k
  · rw [run_eq, e, twice]
  · intro k lo hi eq
    rw [run_eq] at eq
    have a := congrArg exchange eq
    rw [twice] at a
    exact u k lo hi a
  · rw [run_eq, step, twice, v, twice]
  · rw [run_eq, step, twice, w, twice]
  · unfold step
    rw [commutes, twice, j, commutes, twice]

theorem modified5 (k : Nat) :
    Laws 5 (5*k+4) (step false (5*k+4) (by simp [good])) := cycles false _ _
theorem modified7 (k : Nat) :
    Laws 7 (7*k+5) (step true (7*k+5) (by simp [good])) := cycles true _ _

#print axioms modified5
#print axioms modified7
end OPAC.DirectModified
