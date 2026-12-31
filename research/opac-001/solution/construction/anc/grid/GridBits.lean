import GridMain

namespace OPAC.Grid.Bits
/-! Bit lengths of counts and intermediate corner integers. These are
    arithmetic bounds, independent of any particular machine model. -/

variable {p n : Nat} {s : State} {r t : Int} {u v : Word}

theorem massBound (p f : Nat) (s : State) : mass p f s ≤ 2^f := by
  induction f generalizing s with
  | zero => rw [mass, Nat.pow_zero]; split <;> omega
  | succ f ih =>
    rw [mass, Nat.pow_succ, Nat.mul_two]
    exact Nat.add_le_add (ih _) (ih _)

theorem tableBound (a : s.n ≤ n+1) (b : s.b ≤ n) (c : s.r < p) :
    DP.get (DP.table p n) s ≤ 2^(2*n+1) := by
  rw [DP.tableCorrect (by omega) a b c (f:=2*n+1) (by unfold DP.enough; omega)]
  exact massBound _ _ _

-- A prefix of length k leaves at most 2^(2n+1-k) possible endings.
theorem capBound (p n : Nat) (r : Int) (u : Word) :
    cap p n r u ≤ 2^(2*n+1-u.length) := massBound _ _ _

theorem crossBound (h : Prog p n) (r t : Int) (l : u.length ≤ 2*n+1)
    (k : v.length ≤ 2*n+1) :
    cross (cap p n r) (cap p n t) u v ≤ 2^(2*n+1) :=
  Nat.le_trans (rowCap (tree _ _ _) (tree _ _ _) (totals h r t) l k)
    (Nat.le_trans (capBound _ _ _ _) (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))

theorem columnBound (h : Prog p n) (r t : Int) (l : u.length ≤ 2*n+1)
    (k : v.length ≤ 2*n+1) :
    ∀ z ∈ col (cap p n r) (cap p n t) v u, z ≤ 2^(2*n+1) := by
  induction u with
  | nil =>
    intro z e
    simp only [col, List.mem_singleton] at e
    rw [e]; exact crossBound h r t l k
  | cons i w ih =>
    intro z e
    rw [col, List.mem_cons] at e
    rcases e with rfl|e
    · exact crossBound h r t l k
    · exact ih (by simp at l; omega) z e

theorem intermediate (h : Prog p n) (r t : Int) (i j : Bool)
    (l : u.length < 2*n+1) (k : v.length < 2*n+1) :
    let q := cross (cap p n r) (cap p n t)
    let m := q u v
    let x := q (i::u) v
    let y := q u (j::v)
    x*y + m < 2^(4*n+3) := by
  have M := crossBound h r t (Nat.le_of_lt l) (Nat.le_of_lt k)
  have X := crossBound h r t (u:=i::u) (by simp; omega) (Nat.le_of_lt k)
  have Y := crossBound h r t (v:=j::v) (Nat.le_of_lt l) (by simp; omega)
  have XY := Nat.mul_le_mul X Y
  have L : 2^(2*n+1) < 2^(2*n+1+(2*n+1)) := Nat.pow_lt_pow_right (by decide) (by omega)
  rw [← Nat.pow_add] at XY
  rw [show 4*n+3=(2*n+1+(2*n+1))+1 by omega, Nat.pow_succ]
  dsimp only
  omega

theorem tableBits (a : s.n ≤ n+1) (b : s.b ≤ n) (c : s.r < p) :
    (DP.get (DP.table p n) s).log2 + 1 ≤ 2*n+2 := by
  by_cases e : DP.get (DP.table p n) s = 0
  · rw [e, Nat.log2_zero]; omega
  exact (Nat.log2_lt e).mpr (Nat.lt_of_le_of_lt (tableBound a b c)
    (Nat.pow_lt_pow_right (by decide) (by omega)))

theorem cornerBits (h : Prog p n) (r t : Int) (i j : Bool)
    (l : u.length < 2*n+1) (k : v.length < 2*n+1) :
    let q := cross (cap p n r) (cap p n t)
    let m := q u v
    let x := q (i::u) v
    let y := q u (j::v)
    (x*y).log2 + 1 ≤ 4*n+3 ∧ (x*y+m-1).log2 + 1 ≤ 4*n+3 := by
  have B (z : Nat) (a : z < 2^(4*n+3)) : z.log2+1 ≤ 4*n+3 := by
    by_cases e : z = 0
    · rw [e, Nat.log2_zero]; omega
    exact (Nat.log2_lt e).mpr a
  have U := intermediate h r t i j l k
  dsimp only at U ⊢
  exact ⟨B _ (by omega), B _ (by omega)⟩

#print axioms tableBound
#print axioms crossBound
#print axioms columnBound
#print axioms intermediate
#print axioms tableBits
#print axioms cornerBits
end OPAC.Grid.Bits
