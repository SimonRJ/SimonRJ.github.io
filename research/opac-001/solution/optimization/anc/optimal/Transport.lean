import Std
/-! Finite transport on integer weights. Positions distinguish equal entries.
At each edge fix the left fibre in increasing order. A permutation of the
right list represents a competing matching. No reflection is required. -/
namespace OPAC.Transport
abbrev Sorted (xs : List Int) := xs.Pairwise (· ≤ ·)
def distance : List Int → List Int → Nat
| a::xs, b::ys => (a-b).natAbs + distance xs ys
| _, _ => 0

theorem exchange {a b c d : Int} (x : a ≤ b) (y : c ≤ d) :
    (a-c).natAbs + (b-d).natAbs ≤ (a-d).natAbs + (b-c).natAbs := by omega

/-- Move the least right entry into the first pair without increasing cost.
The old first partner takes its place, even when there are ties. -/
theorem bring {c : Int} {ys : List Int} (m : c ∈ ys)
    (lo : ∀ d ∈ ys, c ≤ d) {a : Int} {xs : List Int} (n : (a::xs).length = ys.length)
    (left : ∀ b ∈ xs, a ≤ b) :
    ∃ zs, ys.Perm (c::zs) ∧ distance (a::xs) (c::zs) ≤ distance (a::xs) ys := by
  cases ys with
  | nil => simp at m
  | cons d ds =>
    rcases List.mem_cons.mp m with e|u
    · subst d; exact ⟨ds,.refl _,Nat.le_refl _⟩
    have cd := lo d (by simp)
    suffices ∀ (l r : List Int), c ∈ r → l.length = r.length →
        (∀ b ∈ l, a ≤ b) → ∃ zs, (d::r).Perm (c::zs) ∧
        (a-c).natAbs + distance l zs ≤ (a-d).natAbs + distance l r by
      obtain ⟨zs,p,h⟩ := this xs ds u (by simpa using n) left
      exact ⟨zs,p,h⟩
    intro l
    induction l with
    | nil => intro r h e; cases r <;> simp_all
    | cons b l ih =>
      intro r h e le
      cases r with
      | nil => simp at h
      | cons v r =>
        rcases List.mem_cons.mp h with q|q
        · subst v
          refine ⟨d::r,.swap c d r,?_⟩
          have := exchange (le b (by simp)) cd
          simp only [distance];omega
        · obtain ⟨zs,p,t⟩ := ih r q (by simpa using e) (fun k m => le k (by simp [m]))
          -- Preserve the pair (b,v). The replacement can occur further down.
          exact ⟨v::zs,(.swap v d r : (d::v::r).Perm (v::d::r)) |>.trans ((p.cons v).trans (.swap c v zs)),by simp only [distance] at *;omega⟩

theorem sortedMinimum {xs ys zs : List Int} (x : Sorted xs) (y : Sorted ys)
    (n : xs.length = ys.length) (p : ys.Perm zs) :
    distance xs ys ≤ distance xs zs := by
  induction xs generalizing ys zs with
  | nil => simp [distance]
  | cons a xs ih =>
    cases ys with
    | nil => simp at n
    | cons c ys =>
      obtain ⟨ax,tx⟩ := List.pairwise_cons.mp x
      obtain ⟨cy,ty⟩ := List.pairwise_cons.mp y
      have lo : ∀ d ∈ zs, c ≤ d := by
        intro d m
        rcases List.mem_cons.mp (p.mem_iff.mpr m) with rfl|h
        · exact Int.le_refl _
        · exact cy d h
      obtain ⟨us,q,h⟩ := bring (p.mem_iff.mp (by simp : c ∈ c::ys)) lo (n.trans p.length_eq) ax
      exact Nat.le_trans (Nat.add_le_add_left (ih tx ty (by simpa using n)
        (p.trans q).cons_inv) (a-c).natAbs) h

/-- A nonempty cyclic list of fibres is represented by its first row and
remaining rows. The last edge always returns to the first row. -/
def route (first : List Int) : List Int → List (List Int) → Nat
| x, [] => distance x first
| x, y::ys => distance x y + route first y ys

inductive Matches (first : List Int) : List Int → List (List Int) → Nat → Prop
| close {x z} (p : first.Perm z) : Matches first x [] (distance x z)
| step {x y z ys v} (p : List.Perm y z) (tail : Matches first y ys v) :
    Matches first x (y::ys) (distance x z + v)

theorem aligned (first x : List Int) (ys : List (List Int)) :
    Matches first x ys (route first x ys) := by
  induction ys generalizing x with
  | nil => exact .close (.refl _)
  | cons y ys ih => exact .step (.refl _) (ih y)

theorem routeMinimum {first x : List Int} {ys : List (List Int)} {v : Nat}
    (m : Matches first x ys v) (s : Sorted first) (t : Sorted x)
    (e : x.length = first.length)
    (h : ∀ y ∈ ys, Sorted y ∧ y.length = first.length) :
    route first x ys ≤ v := by
  induction m with
  | close p => exact sortedMinimum t s e p
  | @step x y z ys v p tail ih =>
    obtain ⟨u,f⟩ := h y (by simp)
    exact Nat.add_le_add (sortedMinimum t u (e.trans f.symm) p)
      (ih u f (fun l a => h l (by simp [a])))
#print axioms sortedMinimum
#print axioms aligned
#print axioms routeMinimum
end OPAC.Transport
