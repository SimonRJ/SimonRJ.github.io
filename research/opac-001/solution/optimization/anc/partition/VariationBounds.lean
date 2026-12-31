import Variation

/-!
One additive certificate handles both the rank and the crank and both
optimisations. It is valid for arbitrary words, including a single orbit
containing both ends and arbitrary positive or negative wraps.
-/
namespace OPAC.Variation
open OPAC.Steps OPAC.Jumps
variable {p K h : Int}

def flag (o : Cycle p) : Int := if o.marked then 1 else 0
def hit (x : Int) (o : Cycle p) : Int := if x ∈ o.xs then 1 else 0

noncomputable def rep (hp : 5 ≤ p) (o : Cycle p) (r : Int) : Int :=
  Classical.choose (transversal hp o r)

theorem repSpec (hp : 5 ≤ p) (o : Cycle p) (r : Int) :
    rep hp o r ∈ o.xs ∧ rep hp o r%p=r%p ∧
    ∀ y∈o.xs, y%p=r%p → y=rep hp o r := Classical.choose_spec (transversal hp o r)

/-- Contribution to the two upper tails at h and h+1 (residues h and -h). -/
noncomputable def credit (hp : 5 ≤ p) (h : Int) (o : Cycle p) : Int :=
  (if h ≤ rep hp o h then 1 else 0) - (if h+1 ≤ rep hp o (-h) then 1 else 0)

theorem creditBounds (hp : 5 ≤ p) (h : Int) (o : Cycle p) :
    -1 ≤ credit hp h o ∧ credit hp h o ≤ 1 := by
  unfold credit
  split <;> split <;> omega

theorem badCredit (hp : 5 ≤ p) (eq : p=2*h+1) (o : Cycle p) (q : credit hp h o < 0) :
    rep hp o h ≤ -h-1 ∧ h+1 ≤ rep hp o (-h) := by
  have t := gap (repSpec hp o h).2.1
  unfold credit at q
  split at q <;> split at q <;> omega

theorem markedCredit (hp : 5 ≤ p) (eq : p=2*h+1) (o : Cycle p) (m : o.marked=true) :
    credit hp h o ≠ 0 := by
  have e := repSpec hp o h
  have f := repSpec hp o (-h)
  have s := f.2.2 _ (o.symm m _ e.1) (by
    rw [←Int.zero_sub,Int.sub_emod,e.2.1,←Int.sub_emod,Int.zero_sub])
  have t := gap e.2.1
  unfold credit
  split <;> split <;> omega

def Penalty (o : Cycle p) (a : Int) :=
  0 ≤ a ∧ (Wide o (p+1) → 1 ≤ a) ∧ (Wide o (2*p+1) → 2 ≤ a) ∧
    (Wide o (3*p+1) → 3 ≤ a)

theorem excessPenalty (hp : 5 ≤ p) (o : Cycle p) : Penalty o (excess o) := by
  refine ⟨(estimates hp o).1,?_,?_,?_⟩
  · intro w
    exact wide_excess hp o (a:=0) (by simpa using w)
  · intro w
    exact wide_excess hp o (a:=1) (by rw [show p+p*1+1=2*p+1 by omega];exact w)
  · intro w
    exact wide_excess hp o (a:=2) (by rw [show p+p*2+1=3*p+1 by omega];exact w)

def Fits (o : Cycle p) (b : Int) := ∀ x∈o.xs, ∀ y∈o.xs, y-x ≤ b

/- Fitting p distinct integers in a diameter p-1 interval is consecutivity. -/
open Classical in
noncomputable def exceptional (o : Cycle p) : Int := if Fits o (p-1) then 0 else 1

theorem exceptionalPenalty (hp : 5 ≤ p) (o : Cycle p) (m : Fits o (p+1)) :
    Penalty o (exceptional o) := by
  unfold Penalty exceptional
  refine ⟨by split <;> omega,?_,?_,?_⟩
  · rintro ⟨x,hx,y,hy,t⟩
    split
    · rename_i s;have := s x hx y hy;omega
    · omega
  · rintro ⟨x,hx,y,hy,t⟩
    have := m x hx y hy
    omega
  · rintro ⟨x,hx,y,hy,t⟩
    have := m x hx y hy
    omega

theorem localBound (hp : 5 ≤ p) (eq : p=2*h+1) (big : 3*p+1 ≤ 2*K)
    {o : Cycle p} (e : Ends K o) {a : Int} (w : Penalty o a) :
    hit (-K) o + hit K o ≤ a ∧
    flag o + 2*(hit (-K) o + hit K o) ≤ 2*a + credit hp h o := by
  obtain ⟨n,i,j,k⟩ := w
  have c := creditBounds hp h o
  have f : 0 ≤ flag o ∧ flag o ≤ 1 := by unfold flag;split <;> omega
  have neg := fun q => badCredit hp eq o q
  have u := (repSpec hp o h).1
  have v := (repSpec hp o (-h)).1
  unfold hit
  by_cases l : -K ∈ o.xs
  · rw [ite_eq_left l]
    by_cases r : K ∈ o.xs
    · rw [ite_eq_left r]
      have := k ⟨-K,l,K,r,by omega⟩
      omega
    · rw [ite_eq_right r]
      have t := i (endsWide hp e (.inl l))
      have z : flag o=0 := by
        unfold flag
        rw [ite_eq_right (fun m => r (by simpa using o.symm m _ l))]
      by_cases q : credit hp h o < 0
      · have b := neg q
        have := j ⟨-K,l,_,v,by omega⟩
        omega
      · omega
  · rw [ite_eq_right l]
    by_cases r : K ∈ o.xs
    · rw [ite_eq_left r]
      have t := i (endsWide hp e (.inr r))
      have z : flag o=0 := by unfold flag;rw [ite_eq_right (fun m => l (o.symm m _ r))]
      by_cases q : credit hp h o < 0
      · have b := neg q
        have := j ⟨_,u,K,r,by omega⟩
        omega
      · omega
    · rw [ite_eq_right r]
      by_cases q : credit hp h o < 0
      · have b := neg q
        have := i ⟨_,u,_,v,by omega⟩
        omega
      · unfold flag
        split
        · rename_i m;have := markedCredit hp eq o m;omega
        · omega

#print axioms localBound
#print axioms excessPenalty
#print axioms exceptionalPenalty

def count (os : List (Cycle p)) (f : Cycle p → Int) := (os.map f).sum

theorem count_cons (o : Cycle p) (os : List (Cycle p)) (f : Cycle p → Int) :
    count (o::os) f=f o+count os f := by simp [count]

structure Support (K : Int) (os : List (Cycle p)) : Prop where
  ends : ∀ o∈os, Ends K o
  low : count os (hit (-K))=1
  high : count os (hit K)=1

theorem spreadJump (hp : 5 ≤ p) {os : List (Cycle p)} (s : Support K os) :
    ∃ o∈os, Wide o (p+1) ∧ ∃ d∈cyclic o.xs, p+1 ≤ (d.natAbs:Int) := by
  have aux (ys : List (Cycle p)) (t : 0 < count ys (hit (-K))) : ∃ o∈ys, -K∈o.xs := by
    induction ys with
    | nil => simp [count] at t
    | cons o os ih =>
      rw [count_cons] at t
      by_cases z : -K∈o.xs
      · exact ⟨o,by simp,z⟩
      · have w : hit (-K) o=0 := by simp [hit,z]
        obtain ⟨a,m,n⟩ := ih (by omega)
        exact ⟨a,List.mem_cons_of_mem _ m,n⟩
  obtain ⟨o,m,n⟩ := aux os (by rw [s.low];decide)
  have v := endsWide hp (s.ends o m) (.inl n)
  exact ⟨o,m,v,longJump hp o v⟩

theorem summedPenalty (hp : 5 ≤ p) (eq : p=2*h+1) (os : List (Cycle p))
    (e : ∀ o∈os, Ends K o) {f : Cycle p → Int} (w : ∀ o∈os, Penalty o (f o)) :
    count os (hit (-K)) ≤ count os f ∧ (3*p+1 ≤ 2*K →
    count os (hit (-K))+count os (hit K) ≤ count os f ∧
    count os flag+2*(count os (hit (-K))+count os (hit K)) ≤
      2*count os f+count os (credit hp h)) := by
  induction os with
  | nil => simp [count]
  | cons o os ih =>
    have ce := e o (by simp)
    have cw := w o (by simp)
    have t := ih (fun x m => e x (List.mem_cons_of_mem _ m))
      (fun x m => w x (List.mem_cons_of_mem _ m))
    simp only [count_cons]
    constructor
    · have a : hit (-K) o ≤ f o := by
        unfold hit
        split
        · rename_i m;exact cw.2.1 (endsWide hp ce (.inl m))
        · exact cw.1
      omega
    · intro b
      have := t.2 b
      have := localBound hp eq b ce cw
      omega

/-- General lower-bound certificate. The third case uses the signed
central coefficient, with no restrictions on how many cycles are exceptional. -/
def Target (hp : 5 ≤ p) (h K : Int) (os : List (Cycle p)) (e : Int) :=
  e=1 ∨ (3*p+1 ≤ 2*K ∧ (e=2 ∨ (e=3 ∧ count os (credit hp h) ≤ count os flag-2)))

theorem penaltyLower (hp : 5 ≤ p) (eq : p=2*h+1) {os : List (Cycle p)}
    (s : Support K os) {f : Cycle p → Int} (w : ∀ o∈os, Penalty o (f o))
    {e : Int} (t : Target hp h K os e) : e ≤ count os f := by
  have b := summedPenalty hp eq os s.ends w
  rw [s.low,s.high] at b
  rcases t with rfl|⟨l,z⟩
  · exact b.1
  · have := b.2 l
    omega

theorem totalLower (hp : 5 ≤ p) (os : List (Cycle p)) :
    2*(p-1)*((os.length:Int)+count os excess) ≤ count os total := by
  induction os with
  | nil => simp [count]
  | cons o os ih =>
    have b := (estimates hp o).2.1
    rw [count_cons,count_cons,List.length_cons,Int.natCast_add,Int.natCast_one]
    rw [show (os.length:Int)+1+(excess o+count os excess)=
        1+excess o+((os.length:Int)+count os excess) by omega,Int.mul_add]
    omega

theorem sharpLower (hp : 5 ≤ p) (eq : p=2*h+1) {os : List (Cycle p)}
    (s : Support K os) {e : Int} (t : Target hp h K os e) :
    2*(p-1)*((os.length:Int)+e) ≤ count os total ∧
      ((∀ o∈os, Fits o (p+1)) → e ≤ count os exceptional) := by
  constructor
  · have q := penaltyLower hp eq s (fun o _ => excessPenalty hp o) t
    have z := Int.mul_le_mul_of_nonneg_left
      (show (os.length:Int)+e ≤ (os.length:Int)+count os excess by omega)
      (show 0 ≤ 2*(p-1) by omega)
    have := totalLower hp os
    omega
  · exact fun w => penaltyLower hp eq s (fun o m => exceptionalPenalty hp o (w o m)) t

#print axioms spreadJump
#print axioms sharpLower
end OPAC.Variation
