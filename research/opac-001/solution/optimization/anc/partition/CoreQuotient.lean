import CoreMeaning
import CoreSmall
import Core24
import Core29
import Core34
namespace OPAC.Core
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

def unitStarts : List Key := List.replicate 4 (0,0)
def sideStarts : List Key := List.replicate 4 (0,-1) ++ List.replicate 4 (0,1)

def positive : Nat → List Key
| 4 => starts4
| 9 => starts9
| 14 => starts14
| 19 => starts19
| 24 => starts24 ++ unitStarts
| 29 => starts29
| 34 => starts34 ++ sideStarts
| _ => []

def negative (n : Nat) : List Key := if n=34 then unitStarts else []

def coeff (n : Nat) (j i : Int) : Int :=
  ((positive n).count (j,i):Int) - ((negative n).count (j,i):Int)

def sizes : List Nat := [4,9,14,19,24,29,34]

theorem edgeIdentity : (exceptional ++ unitSlots).Perm (intervals sideStarts) := by
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)

theorem signed (n : Nat) (h : n ∈ sizes) :
    (keys n ++ intervals (negative n)).Perm (intervals (positive n)) := by
  simp [sizes] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simpa [positive,negative,intervals] using tiles4
  · simpa [positive,negative,intervals] using tiles9
  · simpa [positive,negative,intervals] using tiles14
  · simpa [positive,negative,intervals] using tiles19
  · simpa [positive,negative,intervals,unitStarts,unitSlots] using tiles24
  · simpa [positive,negative,intervals] using tiles29
  · have p := tiles34.append_right unitSlots
    rw [List.append_assoc] at p
    apply p.trans
    change (intervals starts34 ++ (exceptional ++ unitSlots)).Perm ((starts34 ++ sideStarts).flatMap interval)
    rw [List.flatMap_append]
    exact edgeIdentity.append_left _

theorem convolution (l : List Key) (j i : Int) :
    (intervals l).count (j,i) = l.count (j,i) + l.count (j,i-1) + l.count (j,i-2)
       + l.count (j,i-3) + l.count (j,i-4) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨a,b⟩
    rw [show intervals ((a,b)::xs) = interval (a,b) ++ intervals xs from List.flatMap_cons, List.count_append,ih]
    simp only [interval,List.count_cons,List.count_nil,beq_iff_eq,Prod.mk.injEq]
    simp only [show b+1=i ↔ b=i-1 by omega, show b+2=i ↔ b=i-2 by omega,
        show b+3=i ↔ b=i-3 by omega, show b+4=i ↔ b=i-4 by omega]
    omega

theorem multiply (n : Nat) (h : n ∈ sizes) (j i : Int) :
    ((keys n).count (j,i):Int) =
      coeff n j i + coeff n j (i-1) + coeff n j (i-2) + coeff n j (i-3) + coeff n j (i-4) := by
  have w := (signed n h).count_eq (j,i)
  rw [List.count_append,convolution,convolution] at w
  unfold coeff
  omega

theorem recurrence (n : Nat) (h : n ∈ sizes) (j i : Int) :
    coeff n j i - coeff n j (i-5) = ((keys n).count (j,i):Int) - ((keys n).count (j,i-1):Int) := by
  have l := multiply n h j i
  have r := multiply n h j (i-1)
  rw [show i-1-1=i-2 by omega,show i-1-2=i-3 by omega,show i-1-3=i-4 by omega,
    show i-1-4=i-5 by omega] at r
  omega

theorem row34 :
    [-6,-5,-4,-3,-2,-1,0,1,2,3,4,5,6].map (coeff 34 0) =
    [4,4,1,20,7,18,-4,18,7,20,1,4,4] := by decide +kernel

theorem centre24 : coeff 24 0 0 = 8 := by decide +kernel

theorem negativity (n : Nat) (j i : Int) :
    coeff n j i < 0 ↔ n=34 ∧ j=0 ∧ i=0 := by
  constructor
  · intro h
    by_cases a : n=34
    · subst n
      by_cases b : j=0 ∧ i=0
      · exact ⟨rfl,b⟩
      have e : (negative 34).count (j,i) = 0 := by
        apply List.count_eq_zero.mpr
        simp [negative,unitStarts]
        omega
      unfold coeff at h
      omega
    · simp [coeff,negative,a] at h; omega
  · rintro ⟨rfl,rfl,rfl⟩
    decide +kernel

#print axioms multiply
#print axioms recurrence
#print axioms row34
#print axioms negativity
end OPAC.Core
