import CoreQuotient
namespace OPAC.Core
open List

/-- The fibre of each of the five positions of a BG-constant interval. -/
structure Run (F : Type) where
  j : Int
  s : Int
  a : F
  b : F
  c : F
  d : F
  e : F

variable {F : Type}
def positions (r : Run F) : List (F × Key) :=
  [(r.a,r.j,r.s),(r.b,r.j,r.s+1),(r.c,r.j,r.s+2),(r.d,r.j,r.s+3),(r.e,r.j,r.s+4)]

def total {α : Type} (f : α → Int) (l : List α) := (l.map f).sum

theorem total_perm {α : Type} (f : α → Int) {l r : List α} (p : l.Perm r) :
    total f l = total f r := by
  induction p with
  | nil => rfl
  | cons a h ih => simp only [total,List.map_cons,List.sum_cons] at *;rw [ih]
  | swap x y l => simp only [total,List.map_cons,List.sum_cons]; omega
  | trans a b ha hb => exact ha.trans hb

theorem total_append {α : Type} (f : α → Int) (l r : List α) :
    total f (l++r)=total f l+total f r := by simp [total]

theorem total_cons {α : Type} (f : α → Int) (x : α) (l : List α) :
    total f (x::l)=f x+total f l := by simp [total]

/-- Twice the lower cut, corrected for unequal residue counts on an individual cycle. -/
def cut (i : Int) : Int :=
  if i%5=4 then (if i<0 then 1 else -1)
  else if i%5=0 then (if i≤0 then -1 else 1)
  else 0

def plus (i : Int) := max (cut i) 0

set_option maxHeartbeats 2500000
theorem cutWindow (s : Int) :
    cut s + cut (s+1) + cut (s+2) + cut (s+3) + cut (s+4) ≤ 0 ∧
    plus s + plus (s+1) + plus (s+2) + plus (s+3) + plus (s+4) ≤ 1 := by
  have h : s%5=0 ∨ s%5=1 ∨ s%5=2 ∨ s%5=3 ∨ s%5=4 := by omega
  rcases h with h|h|h|h|h <;>
    simp [plus,cut,show (s+1)%5=(s%5+1)%5 by omega,
      show (s+2)%5=(s%5+2)%5 by omega,show (s+3)%5=(s%5+3)%5 by omega,
      show (s+4)%5=(s%5+4)%5 by omega,h] <;> split <;> split <;> omega

variable [DecidableEq F]

def mixed (r : Run F) : Int :=
  if r.a=r.b ∧ r.a=r.c ∧ r.a=r.d ∧ r.a=r.e then 0 else 1

def step (x y : F) : Int := if x=y then 0 else 1

def moves (r : Run F) := step r.a r.b + step r.b r.c + step r.c r.d +
    step r.d r.e + step r.e r.a

theorem movesBound (r : Run F) : 2*mixed r ≤ moves r := by
  unfold moves step mixed
  split <;> split <;> split <;> split <;> split <;> split <;> first | decide | grind

def value (z : Key) : Int := if z.1=0 then cut z.2 else 0
def score (x : F) (z : F × Key) : Int := if z.1=x then value z.2 else 0
theorem oneScore (x y : F) (j i : Int) : score x (y,j,i) ≤ plus i := by
  simp only [score,value,plus]
  split <;> try split
  all_goals omega

theorem mixedBound (x : F) (r : Run F) : total (score x) (positions r) ≤ mixed r := by
  have h := cutWindow r.s
  simp only [total,positions,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,mixed]
  split
  · rename_i e
    simp only [← e.1,← e.2.1,← e.2.2.1,← e.2.2.2,score,value]
    split <;> try split
    all_goals omega
  · have := oneScore x r.a r.j r.s
    have := oneScore x r.b r.j (r.s+1)
    have := oneScore x r.c r.j (r.s+2)
    have := oneScore x r.d r.j (r.s+3)
    have := oneScore x r.e r.j (r.s+4)
    omega

theorem bounds (x : F) (rs : List (Run F)) :
    total (score x) (rs.flatMap positions) ≤ total mixed rs ∧
    2*total mixed rs ≤ total moves rs := by
  induction rs with
  | nil => simp [total]
  | cons r rs ih =>
    rw [List.flatMap_cons,total_append,total_cons,total_cons]
    have := mixedBound x r
    have := movesBound r
    omega

def tag (x : F) (l : List Key) := l.map (Prod.mk x)

theorem measured (x : F) : total (score x) (tag x (keys 34)) = 8 := by
  have e : total value (intervals starts34 ++ exceptional) = 8 := by decide +kernel
  rw [← total_perm value tiles34] at e
  simpa [total,tag,List.map_map,Function.comp_def,score] using e

theorem unavoidable (x : F) (rs : List (Run F)) (other : List (F × Key))
    (h : ∀ z ∈ other, z.1 ≠ x)
    (p : (rs.flatMap positions).Perm (tag x (keys 34) ++ other)) :
    8 ≤ total mixed rs ∧ 16 ≤ total moves rs := by
  have z : total (score x) other = 0 := by
    clear p
    induction other with
    | nil => rfl
    | cons a l ih =>
      rw [total_cons,ih (fun b m => h b (List.mem_cons_of_mem _ m))]
      simp [score,h a (by simp)]
  have w := bounds x rs
  rw [total_perm _ p,total_append, measured,z] at w
  omega

#print axioms unavoidable
end OPAC.Core
