import Main
/-! Coordinate and parity checks for the initial coefficient families. -/
namespace OPAC.Local
open Lattice (T Q D)

theorem doubled (a b : Int) :
    T a=2*tri a ∧ Q a b=2*(tri (-a)+tri (-b)+2*a*b) ∧
    D a b=2*(Franklin.pentWeight a + Franklin.pentWeight b) := by
  have x := productEven (-a)
  have y := productEven (-b)
  have u := Cell.evenD a
  have v := Cell.evenD b
  unfold Q D
  exact ⟨productEven a,by grind,by grind⟩

theorem coefficientEven (x : Cell) : Cell.energy x % 2=0 := by
  cases x with
  | f i m d x =>
    rw [Cell.energy,(doubled m m).1]
    omega
  | h t a b d =>
    rw [Cell.energy,Tiles.height]
    obtain ⟨_,x,y⟩ := doubled a b
    split <;> omega

theorem boundary (t : Int) :
    Q 0 t=T (-t) ∧ Q t 0=T (-t) ∧ Q (-1) t=T (t-1)-2 ∧ Q t (-1)=T (t-1)-2 := by
  unfold Q T;grind

theorem crossing (m : Int) :
    Tiles.degree .qm (-1) (-m-1)=3*m+6 ∧
    Q (-1) (-m-1)=T m+6*m+4 := by
  rw [Tiles.degree]
  unfold Q T
  grind

theorem negativeCone (a b : Int) (x : a<0) (y : b<0) :
    (a.natAbs:Int) + b.natAbs ≤ 2*a*b := by
  have z := Int.mul_nonneg (show 0≤ -a-1 by omega) (show 0≤ -b-1 by omega)
  have s : (a.natAbs:Int) = -a := by omega
  have t : (b.natAbs:Int) = -b := by omega
  rw [s,t]
  grind

theorem latticeGrowth (t : Tiles.Tag) (a b : Int) (d : Bool) (h : Tiles.legal t a b d) :
    let L := (a.natAbs:Int)+b.natAbs
    a*a+b*b-L ≤ Tiles.height t a b ∧
    (Tiles.degree t a b).natAbs ≤ 3*L+2 := by
  dsimp only
  constructor
  · rw [Tiles.height]
    have ha : -(a.natAbs:Int) ≤ a := by omega
    have hb : -(b.natAbs:Int) ≤ b := by omega
    split
    · have sq (u : Int) : 0 ≤ u*u := by
        by_cases e : 0≤u
        · exact Int.mul_nonneg e e
        exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg (by omega) (by omega))
      have sa := sq a
      have sb := sq b
      unfold D;grind
    · rename_i e
      have z : 0≤a*b := by
        rcases h.2.resolve_left e with ⟨x,y⟩|⟨x,y⟩
        · exact Int.mul_nonneg x y
        exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg x y)
      unfold Q;grind
  · cases t <;> simp only [Tiles.degree] <;> omega

theorem weightedLower (k j m : Int) (x : Shape) (d : Bool)
    (g : k=2 ∨ k=3) (v : Cell.valid k (.f j m d x)) :
    k*(T m+2*m)+(k-1)*(2*x.sum) ≤ k*Cell.energy (.f j m d x)+2*j := by
  have t := cutSpec (xs:=x) v.2.1
  have lb : (width x:Int)-x.length+k*m≤j := v.2.2.1
  rw [Cell.energy]
  rcases g with rfl|rfl <;> omega

theorem chargeAtPin (u : Int) :
    Intervals.pairIndex (if u<0 then u else u+1)= -(u.natAbs:Int) := by
  unfold Intervals.pairIndex;split <;> omega

theorem exceptionalLength (i : Int) : (Franklin.pent i).length=i.natAbs := by
  simp [Franklin.pent]

theorem uniqueBase (r i : Int) (hr : r=(i-1)%3) :
    ∃ b u : Int, (b=r-3 ∨ b=r) ∧ i=1+b+6*u ∧
      ∀ c v : Int, (c=r-3 ∨ c=r) → i=1+c+6*v → c=b ∧ v=u := by
  by_cases e : (i-1-r)%6=0
  · exact ⟨r,(i-1-r)/6,.inr rfl,by omega,by intros;omega⟩
  · exact ⟨r-3,(i-1-r+3)/6,.inl rfl,by omega,by intros;omega⟩

theorem groupIff (k i n w : Int) (x : Cell) (g : k=2 ∨ k=3) (d : w=0 ∨ w=2) :
    Cell.group k i n w x ↔ ∃ t : Int, Cell.slice k (i+k*t) (n-w*t) x := by
  unfold Cell.group Cell.slice
  constructor
  · rintro ⟨v,a,b⟩
    refine ⟨(x.index-i)/k,v,?_⟩
    rcases g with rfl|rfl <;> rcases d with rfl|rfl <;> omega
  · rintro ⟨t,v,a,b⟩
    refine ⟨v,?_⟩
    rw [a,b]
    rcases g with rfl|rfl <;> rcases d with rfl|rfl <;> omega

#print axioms coefficientEven
#print axioms negativeCone
#print axioms latticeGrowth
#print axioms weightedLower
#print axioms groupIff
end OPAC.Local
