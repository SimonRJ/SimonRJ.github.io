import MixedDurfee

/-!
The two vectors in a code are literal multiplicities of partitions
with parts at most d. The length d is the side of the largest square,
characterized by counting rows of length at least a given integer.
-/
namespace OPAC.Durfee

def partsOf : Shape → Shape
| [] => []
| a::u => pad (a+u.sum) (partsOf u)

theorem partsStats (u : Shape) :
    Valid u.length (partsOf u) ∧ (partsOf u).length=u.sum ∧ (partsOf u).sum=mass u := by
  induction u with
  | nil => exact ⟨trivial,rfl,rfl⟩
  | cons a u ih =>
    obtain ⟨v,l,m⟩ := ih
    obtain ⟨g,q,r⟩ := padSpec v (n:=a+u.sum) (by omega)
    have e := (cutSpec g).2.2.1
    rw [r,q,m] at e
    exact ⟨g,q,by rw [mass,List.sum_cons,partsOf];omega⟩

theorem shiftedCount (u : Shape) (j : Nat) :
    (u.map Nat.succ).count (j+1)=u.count j := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    simp [List.count_cons,ih]

theorem noZero {d : Nat} {u : Shape} (g : Valid d u) : u.count 0=0 := by
  induction u generalizing d with
  | nil => rfl
  | cons a u ih =>
    have h : a≠0 := Nat.ne_of_gt g.1
    simp [h,ih g.2.2]

theorem multiplicity (u : Shape) (j : Nat) :
    (partsOf u).count (j+1)=(u[j]?).getD 0 := by
  induction u generalizing j with
  | nil => rfl
  | cons a u ih =>
    obtain ⟨v,l,_⟩ := partsStats u
    rw [partsOf,pad,List.count_append,shiftedCount,List.count_replicate,l]
    cases j with
    | zero => simp [noZero v]
    | succ j => simp [ih]

def vector : Nat → Shape → Shape
| 0,_ => []
| d+1,x => (x.length-(cut x).length)::vector d (cut x)

theorem vectorSpec (d : Nat) (x : Shape) (g : Valid d x) :
    (vector d x).length=d ∧ partsOf (vector d x)=x := by
  induction d generalizing x with
  | zero =>
    cases x with
    | nil => exact ⟨rfl,rfl⟩
    | cons => simp [Valid] at g;omega
  | succ d ih =>
    obtain ⟨v,l,_,e⟩ := cutSpec g
    obtain ⟨h,b⟩ := ih _ v
    have t := (partsStats (vector d (cut x))).2.1
    rw [b] at t
    rw [vector,List.length_cons,h,partsOf,b,←t,Nat.sub_add_cancel l,e]
    exact ⟨rfl,rfl⟩

theorem vectorParts (u : Shape) : vector u.length (partsOf u)=u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    obtain ⟨v,l,_⟩ := partsStats u
    obtain ⟨_,s,r⟩ := padSpec v (n:=a+u.sum) (by omega)
    rw [List.length_cons,partsOf,vector,r,ih,s,l,Nat.add_sub_cancel]

def rows (d : Nat) : Shape → Nat
| [] => 0
| a::u => (if d≤a then 1 else 0)+rows d u

theorem zeroRows (x : Shape) (b d : Nat) (g : Valid b x) (h : b<d) :
    rows d x=0 := by
  induction x generalizing b with
  | nil => rfl
  | cons a x ih =>
    have w : a ≤ b := g.2.1
    rw [rows,ite_eq_right (by omega),ih a g.2.2 (by omega)]

theorem rowsCut (x : Shape) (d : Nat) (h : 0<d) :
    rows d (cut x)=rows (d+1) x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [cut,rows]
    split
    · rw [ite_eq_right (by omega),Nat.zero_add,ih]
    · rw [rows,ih]
      split <;> split <;> omega

theorem readSide (k : Nat) (x : Shape) (g : IsPart x) (l : x.length≤k) (d : Nat) :
    d≤(read k x).1.length ↔ d≤rows d x := by
  induction k generalizing x d with
  | zero =>
    have e : x=[] := List.length_eq_zero_iff.mp (by omega)
    subst x;rfl
  | succ k ih =>
    cases x with
    | nil => rfl
    | cons a xs =>
      have t : Valid a xs := g.2.2
      have p : 0<a := g.1
      obtain ⟨v,b,_,_⟩ := cutSpec t
      rw [List.length_cons] at l
      cases d with
      | zero => exact iff_of_true (Nat.zero_le _) (Nat.zero_le _)
      | succ d =>
        rw [read,rows]
        simp only [List.length_cons]
        by_cases z : d=0
        · subst d;rw [ite_eq_left (show 0+1≤a by omega)];omega
        · have eq := ih (cut xs) (cap v).1 (by omega) d
          rw [rowsCut xs d (by omega)] at eq
          split
          · omega
          · have w := zeroRows xs a (d+1) t (by omega)
            omega

theorem side (x : Shape) (g : IsPart x) (d : Nat) :
    d≤(encode x).1.length ↔ d≤rows d x :=
  readSide x.length x g (Nat.le_refl _) d

#print axioms multiplicity
#print axioms vectorSpec
#print axioms vectorParts
#print axioms side
end OPAC.Durfee
