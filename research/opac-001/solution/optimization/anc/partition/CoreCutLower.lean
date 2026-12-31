import CoreCutScore
namespace OPAC.Core.Cut
open List

structure Cycle (F : Type) where
  start : Int
  first : F
  rest : List F

variable {F A : Type}
def sites (r : Cycle F) := walk r.start (r.first::r.rest)
def Size (p : Nat) (r : Cycle F) := r.rest.length+1=p
def Sizes (p : Nat) (l : List (Cycle F)) := ∀ r∈l, Size p r

/-- A disjoint packing of actual objects, each row read in cyclic order
starting at its least weight. -/
def Covers (f : A → F × Int) (objects : List A) (p : Nat) (rs : List (Cycle F)) :=
  Sizes p rs ∧ ∃ rows : List (List A), rows.flatten.Perm objects ∧
    rows.map (List.map f) = rs.map sites

theorem cover_iff (f : A → F × Int) (objects : List A) (p : Nat) (rs : List (Cycle F)) :
    Covers f objects p rs ↔ Sizes p rs ∧ (rs.flatMap sites).Perm (objects.map f) := by
  constructor
  · rintro ⟨g,rows,a,b⟩
    have h := a.map f
    rw [List.map_flatten,b] at h
    exact ⟨g,h⟩
  · rintro ⟨g,h⟩
    obtain ⟨xs,d,e⟩ := relabel f h.symm
    obtain ⟨rows,u,t⟩ := groupByRows f (ys := rs.map sites) e
    exact ⟨g,rows,u ▸ d,t⟩

/-- Finite Laurent polynomial identity, written as a multiset equality
after moving the negative starts to the other side of the equation. -/
def Divisible (p : Nat) (entries pos neg : List (F × Int)) :=
  (entries ++ expand p neg).Perm (expand p pos)

variable [DecidableEq F]
def coefficient (pos neg : List (F × Int)) (z : F × Int) : Int :=
  (pos.count z : Int) - neg.count z

def variableRow (r : Cycle F) : Int := if ∀ b∈r.rest, b=r.first then 0 else 1

def path : F → List F → F → Int
| a,[],b => step a b
| a,x::l,b => step a x + path x l b

def changes (r : Cycle F) := path r.first r.rest r.first

theorem pathAppend (a x b : F) (l r : List F) :
    path a (l++x::r) b = path a l x + path x r b := by
  induction l generalizing a with
  | nil => rfl
  | cons y l ih =>
    rw [List.cons_append,path,ih,path,Int.add_assoc]

theorem pathBound (a b : F) (l : List F) : step a b ≤ path a l b := by
  induction l generalizing a with
  | nil => exact Int.le_refl _
  | cons x l ih =>
    rw [path]
    have := ih x
    have m : step a b ≤ step a x + step x b := by
      unfold step
      split <;> split <;> split <;> grind
    omega

theorem changesBound (r : Cycle F) : 2*variableRow r ≤ changes r := by
  rw [variableRow,changes]
  split
  · have := pathBound r.first r.first r.rest
    simpa [step] using this
  · rename_i g
    have n : ∃ x∈r.rest, x≠r.first := by
      apply Classical.byContradiction
      intro h
      exact g (fun x m => Classical.byContradiction (fun e => h ⟨x,m,e⟩))
    obtain ⟨x,m,e⟩ := n
    obtain ⟨l,t,f⟩ := List.append_of_mem m
    rw [f,pathAppend]
    have a := pathBound r.first x l
    have b := pathBound x r.first t
    simp [step,e,Ne.symm e] at a b
    omega

theorem oneBound {p : Nat} (t : Int) (x : F) (r : Cycle F) (h : 2≤p) (s : Size p r) :
    total (price p t x) (sites r) ≤ variableRow r := by
  have e : (r.first::r.rest).length=p := s
  rw [variableRow,sites]
  split
  · rename_i g
    rw [priceWalk _ _ _ _ r.first _ (by simp;exact g),e,markShift _ _ (by omega)]
    split <;> try split
    all_goals omega
  · exact walkBound _ _ _ _ (by omega) (by rw [e];omega)

theorem bound {p : Nat} (t : Int) (x : F) (rs : List (Cycle F)) (h : 2≤p) (s : Sizes p rs) :
    total (price p t x) (rs.flatMap sites) ≤ total variableRow rs ∧
    2*total variableRow rs ≤ total changes rs := by
  induction rs with
  | nil => simp [total]
  | cons r rs ih =>
    rw [List.flatMap_cons,total_append,total_cons,total_cons]
    have := ih (fun u m => s u (List.mem_cons_of_mem _ m))
    have := oneBound t x r h (s r (by simp))
    have := changesBound r
    omega

theorem price_identity {p : Nat} (t : Int) (x : F) {entries pos neg : List (F × Int)}
    (h : 2≤p) (u : Divisible p entries pos neg) :
    total (price p t x) entries = -2*coefficient pos neg (x,t) := by
  have w := total_perm (price p t x) u
  rw [total_append,priceExpand _ _ _ h,priceExpand _ _ _ h] at w
  unfold coefficient
  omega

theorem lower {p : Nat} (t : Int) (x : F) (f : A → F × Int) (objects : List A)
    {pos neg : List (F × Int)} {d : Int} (h : 2≤p)
    (u : Divisible p (objects.map f) pos neg) (e : coefficient pos neg (x,t) = -d)
    (rs : List (Cycle F)) (g : Covers f objects p rs) :
    2*d ≤ total variableRow rs ∧ 4*d ≤ total changes rs := by
  obtain ⟨s,v⟩ := (cover_iff ..).mp g
  have w := bound t x rs h s
  rw [total_perm _ v,price_identity _ _ h u,e] at w
  omega

#print axioms lower
end OPAC.Core.Cut
