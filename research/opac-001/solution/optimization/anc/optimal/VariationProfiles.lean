import VariationPatterns

/-! Pass from a given list of weights, in any order, to the aggregate
cycle inequalities. The two upper tails are read directly from that list. -/
namespace OPAC.Variation
open OPAC.Steps OPAC.Jumps
variable {p K h : Int}

def weights (os : List (Cycle p)) := os.flatMap Cycle.xs

theorem cardinality (os : List (Cycle p)) :
    ((weights os).length:Int)=p*(os.length:Int) := by
  induction os with
  | nil => simp [weights]
  | cons o os ih =>
    unfold weights at *
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Int.natCast_add,
      Int.natCast_one,o.len,ih,Int.mul_add,Int.mul_one]
    omega

private theorem singletonFilter (xs : List Int) (f : Int → Bool) (d : xs.Nodup)
    (a : Int) (sub : ∀ x∈xs, f x=true → x=a) :
    ((xs.filter f).length:Int) = if a∈xs ∧ f a=true then 1 else 0 := by
  have m : a∈xs.filter f ↔ a∈xs ∧ f a=true := List.mem_filter
  have u : ∀ x∈xs.filter f, x=a := fun x b =>
    sub x (List.mem_filter.mp b).1 (List.mem_filter.mp b).2
  have n : (xs.filter f).Nodup := d.sublist List.filter_sublist
  simp only [←m]
  generalize xs.filter f=ys at u n ⊢
  cases ys with
  | nil => simp
  | cons x ys =>
    have z := u x (by simp)
    subst x
    have g : ys=[] := by
      cases ys with
      | nil => rfl
      | cons y ys =>
        have b := u y (by simp)
        have := (List.nodup_cons.mp n).1
        simp [b] at this
    simp [g]

theorem hitCount (os : List (Cycle p)) (a : Int) :
    count os (hit a)=((weights os).count a:Int) := by
  induction os with
  | nil => simp [count,weights]
  | cons o os ih =>
    have v := singletonFilter o.xs (fun x => x==a) (noRepeats o) a (by simp)
    have w : hit a o=(o.xs.count a:Int) := by
      rw [List.count_eq_length_filter]
      simpa [hit] using v.symm
    rw [count_cons,w,ih]
    simp [weights,List.count_append]

def upper (p r b : Int) (xs : List Int) : Int :=
  ((xs.filter (fun x => decide (x%p=r%p ∧ b≤x))).length:Int)

def centre (p h : Int) (xs : List Int) := upper p h h xs-upper p (-h) (h+1) xs

theorem centrePerm {xs ys : List Int} (e : xs.Perm ys) (p h : Int) :
    centre p h xs=centre p h ys := by
  unfold centre upper
  rw [(e.filter _).length_eq,(e.filter _).length_eq]

theorem upperRep (hp : 3 ≤ p) (o : Cycle p) (r b : Int) :
    upper p r b o.xs=if b ≤ rep hp o r then 1 else 0 := by
  obtain ⟨m,z,t⟩ := repSpec hp o r
  have u := singletonFilter o.xs (fun x => decide (x%p=r%p ∧ b≤x)) (noRepeats o)
    (rep hp o r) (fun x hx g => t x hx (of_decide_eq_true g).1)
  simpa [upper,m,z] using u

theorem centreCount (hp : 3 ≤ p) (h : Int) (os : List (Cycle p)) :
    count os (credit hp h)=centre p h (weights os) := by
  induction os with
  | nil => simp [weights,centre,upper,count]
  | cons o os ih =>
    have u : credit hp h o=centre p h o.xs := by
      unfold centre credit
      rw [upperRep hp,upperRep hp]
    rw [count_cons,u,ih]
    simp only [weights,List.flatMap_cons,centre,upper,List.filter_append,List.length_append,
      Int.natCast_add]
    omega

/-- Abstract input profile expressed solely in terms of a given inventory. -/
structure Profile (K : Int) (xs : List Int) : Prop where
  ends : ∀ x∈xs, -K ≤ x ∧ x ≤ K ∧ x ≠ -K+1 ∧ x ≠ K-1
  low : xs.count (-K)=1
  high : xs.count K=1

theorem inventorySupport {xs : List Int} (s : Profile K xs) {os : List (Cycle p)}
    (b : (weights os).Perm xs) : Support K os := by
  constructor
  · intro o m x n
    exact s.ends x (b.mem_iff.mp (List.mem_flatMap.mpr ⟨o,m,n⟩))
  · rw [hitCount,b.count_eq,s.low];rfl
  · rw [hitCount,b.count_eq,s.high];rfl

/-- Profiles give the number of orbits as an exact quotient. -/
theorem orbitCount (hp : 3 ≤ p) {xs : List Int} {os : List (Cycle p)}
    (b : (weights os).Perm xs) : (xs.length:Int)/p=(os.length:Int) := by
  rw [←b.length_eq,cardinality,Int.mul_comm]
  exact Int.mul_ediv_cancel _ (by omega)

def Optima (p e : Int) (xs : List Int) (os : List (Cycle p)) :=
  (∃ o∈os, Wide o (p+1) ∧ ∃ d∈cyclic o.xs, p+1 ≤ (d.natAbs:Int)) ∧
  2*(p-1)*((xs.length:Int)/p+e) ≤ count os total ∧
  ((∀ o∈os, Fits o (p+1)) → e ≤ count os exceptional) ∧
  ((∀ o∈os, Pattern o) → count os exceptional=e →
    (∀ o∈os, Fits o (p+1) ∧ BoundedBy (p+1) (cyclic o.xs)) ∧
    count os total=2*(p-1)*((xs.length:Int)/p+e))

theorem profileBounds (hp : 3 ≤ p) (eq : p=2*h+1) {xs : List Int} (s : Profile K xs)
    {os : List (Cycle p)} (b : (weights os).Perm xs)
    {fixed e : Int} (f : count os flag=fixed)
    (g : e=1 ∨ (3*p+1 ≤ 2*K ∧ (e=2 ∨ (e=3 ∧ centre p h xs ≤ fixed-2)))) :
    Optima p e xs os := by
  have r := inventorySupport s b
  have t : Target hp h K os e := by
    unfold Target
    rw [centreCount,centrePerm b,f]
    exact g
  have u := sharpLower hp eq r t
  unfold Optima
  rw [orbitCount hp b]
  refine ⟨spreadJump hp r,u.1,u.2,?_⟩
  intro v w
  rw [←w]
  exact attain hp os v

#print axioms cardinality
#print axioms centreCount
#print axioms inventorySupport
#print axioms profileBounds
end OPAC.Variation
