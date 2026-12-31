import Certificates
namespace OPAC.Words

def cellRow (x : Shape) (i : Nat) : Int := (x[i]?.getD 0 : Nat)
theorem rowExt {x y : Shape} {b c : Nat} (hx : Valid b x) (hy : Valid c y)
    (h : ∀ i, cellRow x i = cellRow y i) : x = y := by
  induction x generalizing y b c with
  | nil =>
    cases y with
    | nil => rfl
    | cons a l =>
      have g := h 0
      simp [cellRow] at g
      have := hy.1
      omega
  | cons a l ih =>
    cases y with
    | nil =>
      have g := h 0
      simp [cellRow] at g
      have := hx.1
      omega
    | cons d t =>
      have eq := h 0
      simp [cellRow] at eq
      have ht := ih hx.2.2 hy.2.2 (by
        intro i
        simpa [cellRow] using h (i+1))
      rw [ht,show a=d by omega]

-- Edges of the alternating graph include their direction. The source
-- and sink predicates specify the unmatched left and right vertices.
structure Digraph where
  edge : Shape → Shape → Prop
  start : Shape → Prop
  stop : Shape → Prop

variable {G : Digraph} {n : Nat}
structure Route (G : Digraph) (n : Nat) where
  x : Nat → Shape
  begins : G.start (x 0)
  ends : G.stop (x n)
  edges : ∀ i, i<n → G.edge (x i) (x (i+1))
  valid : ∀ i, i≤n → ∃ b, Valid b (x i)

def minimal (G : Digraph) (n : Nat) := ∀ m, Route G m → n ≤ m

theorem layer (P R : Route G n) (h : minimal G n) (i j : Nat) (hi : i≤n)
    (hj : j≤n) (join : P.x i=R.x j) : j ≤ i := by
  let z := fun k => if k≤i then P.x k else R.x (j+k-i)
  have front : ∀ k, k≤i → z k=P.x k := by intro k u; simp [z,u]
  have back : ∀ k, i≤k → z k=R.x (j+k-i) := by
    intro k u
    by_cases q : k=i
    · subst k; simp [z,join]
    · simp [z,show ¬k≤i by omega]
  have g : n ≤ n-j+i := by
    apply h
    refine ⟨z,?_,?_,?_,?_⟩
    · rw [front 0 (by omega)]; exact P.begins
    · rw [back _ (by omega),show j+(n-j+i)-i=n by omega]; exact R.ends
    · intro k hk
      by_cases e : k<i
      · rw [front _ (by omega),front _ (by omega)]; exact P.edges k (by omega)
      · rw [back _ (by omega),back _ (by omega),show j+(k+1)-i=j+k-i+1 by omega]
        exact R.edges _ (by omega)
    · intro k hk
      by_cases e : k<i
      · rw [front _ (by omega)]; exact P.valid _ (by omega)
      · rw [back _ (by omega)]; exact R.valid _ (by omega)
  omega

def sameWord (P R : Route G n) := ∀ k, k<n → ∀ i,
    cellRow (P.x (k+1)) i - cellRow (P.x k) i =
    cellRow (R.x (k+1)) i - cellRow (R.x k) i

theorem disjointOrEqual (P R : Route G n) (h : minimal G n) (w : sameWord P R)
    (i j : Nat) (hi : i≤n) (hj : j≤n) (join : P.x i=R.x j) :
    i=j ∧ ∀ k, k≤n → P.x k=R.x k := by
  have e := Nat.le_antisymm (layer R P h j i hj hi join.symm) (layer P R h i j hi hj join)
  subst j
  refine ⟨rfl,?_⟩
  intro k hk
  obtain ⟨b,u⟩ := P.valid k hk
  obtain ⟨c,v⟩ := R.valid k hk
  apply rowExt u v
  intro t
  have constant : ∀ l, l ≤ n →
      cellRow (P.x l) t - cellRow (R.x l) t = cellRow (P.x 0) t - cellRow (R.x 0) t := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      intro hl
      have := ih (by omega)
      have := w l (by omega) t
      omega
  have a := constant i hi
  rw [join] at a
  have := constant k hk
  omega
#print axioms disjointOrEqual
end OPAC.Words
