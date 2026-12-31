import VariationProfiles
import Slots

/-!
Build the actual lists of attaining words from two coefficient
functions indexed by midpoint. Both kinds of word carry an explicit
involution of their copies, reflecting weights and marking fixed orbits.
-/
namespace OPAC.Variation
open OPAC.Steps OPAC.Jumps OPAC.Fibre
noncomputable section
open Classical
variable {X : Type} {h : Nat} {p : Int}

def paperWord (p h j : Int) (bend : Bool) :=
  if bend then bent p (j-h-1) else straight p (j-h)

theorem wordReflection (hp : 3 ≤ p) {h : Int} (eq : p=2*h+1) (j m : Int) (bend : Bool) :
    m∈paperWord p h j bend ↔ -m∈paperWord p h (-j) bend := by
  cases bend
  · simp only [paperWord,Bool.false_eq_true,↓reduceIte,straightMem hp,Interval];omega
  · simp only [paperWord,↓reduceIte,bentMem hp,Exceptional];omega

def unitWord (hp : 3 ≤ p) (eq : p=2*(h:Int)+1)
    (B : World X) (bend : Bool) (x : X) : Cycle p where
  xs := paperWord p h (B.wt x) bend
  len := by
    unfold paperWord
    split
    · exact (wordMoves hp _).2.2.1
    · exact (wordMoves hp _).1
  step := by
    unfold paperWord
    split
    · exact (wordMoves hp _).2.2.2
    · exact (wordMoves hp _).2.1
  marked := decide (B.rev x=x)
  symm := by
    intro f m u
    have w := B.flip x
    rw [of_decide_eq_true f] at w
    have q := (wordReflection hp eq _ _ _).mp u
    rw [←w] at q
    exact q

theorem unitReflect (hp : 3 ≤ p) (eq : p=2*(h:Int)+1)
    (B : World X) (bend : Bool) (x : X) (m : Int) :
    (m∈(unitWord hp eq B bend x).xs ↔ -m∈(unitWord hp eq B bend (B.rev x)).xs) ∧
    ((unitWord hp eq B bend x).marked=true ↔ B.rev x=x) := by
  simp only [unitWord,B.flip,decide_eq_true_eq]
  exact ⟨wordReflection hp eq _ _ _,trivial⟩

def rowList (hp : 3 ≤ p) (eq : p=2*(h:Int)+1) (B : World X) (bend : Bool) :=
  B.all.map (unitWord hp eq B bend)

theorem rowListData (hp : 3 ≤ p) (eq : p=2*(h:Int)+1) (B : World X) (bend : Bool) :
    (∀ o∈rowList hp eq B bend, Pattern o) ∧
    count (rowList hp eq B bend) flag=B.s ∧
    count (rowList hp eq B bend) exceptional=(if bend then (B.all.length:Int) else 0) := by
  refine ⟨?_,?_,?_⟩
  · intro o m
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
    cases bend
    · exact ⟨_,.inl rfl⟩
    · exact ⟨_,.inr rfl⟩
  · change Fibre.total (B.all.map _) _=_
    rw [totalMap]
    apply byTerms
    intro x _
    change (if decide (B.rev x=x) then (1:Int) else 0)=ind (B.rev x=x)
    by_cases t : B.rev x=x <;> simp [t]
  · change Fibre.total (B.all.map _) _=_
    rw [totalMap]
    have g : (if bend then (B.all.length:Int) else 0)=
        Fibre.total B.all (fun _ => if bend then 1 else 0) := by
      rw [totalConst]
      split <;> simp
    rw [g]
    apply byTerms
    intro x _
    cases bend
    · have w : Fits (unitWord hp eq B false x) (p-1) := by
        simp only [Fits,unitWord,paperWord,Bool.false_eq_true,↓reduceIte,straightMem hp,Interval]
        omega
      simp [exceptional,w]
    · have w : ¬Fits (unitWord hp eq B true x) (p-1) := by
        simp only [Fits,unitWord,paperWord,↓reduceIte,bentMem hp,Exceptional]
        intro t
        have := t (B.wt x-h-1) (by omega) (B.wt x-h-1+p+1) (by omega)
        omega
      simp [exceptional,w]

private theorem intervalMultiplicity (hp : 3 ≤ p) (eq : p=2*(h:Int)+1)
    (j m : Int) :
    (if m∈straight p (j-h) then (1:Int) else 0) =
    Fibre.total (indices h).all (fun i => ind (j+shift h 1 i.val=m)) := by
  by_cases b : m∈straight p (j-h)
  · have u := (straightMem hp _ _).mp b
    unfold Interval at u
    let i : Idx h := ⟨(m-j+h).toNat,by omega⟩
    have v : j+shift h 1 i.val=m := by simp [shift,i];omega
    rw [ite_eq_left b,onePoint (indices h).nodup ((indices h).full i),yes v]
    intro k _ ne
    apply no
    intro z
    apply ne
    apply Subtype.ext
    simp [shift] at v z
    omega
  · have z (i : Idx h) : j+shift h 1 i.val≠m := by
      intro e
      apply b
      rw [straightMem hp]
      unfold Interval
      have := i.property
      simp [shift] at e
      omega
    simp [b,z,totalConst]

theorem straightHist (hp : 3 ≤ p) (eq : p=2*(h:Int)+1) (B : World X) (m : Int) :
    count (rowList hp eq B false) (hit m)=expand h 1 B.n m := by
  rw [←slotsHist]
  change Fibre.total (B.all.map _) _ =
    Fibre.total (pairs B.all (fun _ => (indices h).all))
      (fun t => ind (B.wt t.1+shift h 1 t.2.val=m))
  rw [pairSum,totalMap]
  apply byTerms
  intro x _
  exact intervalMultiplicity hp eq (B.wt x) m

theorem bentHist (hp : 3 ≤ p) (eq : p=2*(h:Int)+1) (B : World X) (m : Int) :
    count (rowList hp eq B true) (hit m)=
      expand h 1 B.n (m+1)-expand h 1 B.n m+expand h 1 B.n (m-1) := by
  rw [←straightHist hp eq,←straightHist hp eq,←straightHist hp eq]
  change Fibre.total (B.all.map _) _=
    Fibre.total (B.all.map _) _-Fibre.total (B.all.map _) _+Fibre.total (B.all.map _) _
  rw [totalMap,totalMap,totalMap,totalMap,←totalSub,←totalAdd]
  apply byTerms
  intro x _
  simp only [hit,unitWord,paperWord,Bool.false_eq_true,↓reduceIte,
    straightMem hp,bentMem hp,Interval,Exceptional]
  split <;> split <;> split <;> split <;> omega

/-- For intervals, C j counts starts j-h. For E words, it counts
starts j-h-1. The integer s is the number of reversal-fixed words. -/
structure Census (C : Int → Int) (N s : Nat) : Prop where
  lim : limit C N
  pos : ∀ j, 0≤C j
  sym : ∀ j, C (-j)=C j
  cap : (s:Int)≤C 0
  par : (C 0).toNat%2=s%2

variable {C T : Int → Int} {M N s t : Nat}

def family (c : Census C N s) := centers c.lim c.sym s

theorem familyData (c : Census C N s) :
    (family c).n=C ∧ (family c).s=s ∧
    ((family c).all.length:Int)=Fibre.total (span N) C := by
  refine ⟨centersHist _ _ _ c.pos,centersFixed _ _ _ c.cap c.par,?_⟩
  have u := copiesSum C c.lim (fun _ => 1)
  simp only [totalConst,List.length_range,Int.mul_one] at u
  refine u.trans ?_
  apply byTerms
  intro x _
  have := c.pos x
  omega

def assembled (hp : 3 ≤ p) (eq : p=2*(h:Int)+1) (c : Census C N s) (r : Census T M t) :=
  rowList hp eq (family c) false ++ rowList hp eq (family r) true

private theorem combine (a b : List (Cycle p)) (f : Cycle p → Int) :
    count (a++b) f=count a f+count b f := by simp [count,List.sum_append]

/-- B is split as the interval quotient C and the E quotient
T shifted by -1,0,1 with signs +,-,+. This is the coefficient form
of multiplying that split by the centred p-term geometric series. -/
def Split (h : Nat) (C T : Int → Int) (xs : List Int) :=
  ∀ m, (xs.count m:Int)=expand h 1 C m+
    (expand h 1 T (m+1)-expand h 1 T m+expand h 1 T (m-1))

theorem assembleData (hp : 3 ≤ p) (eq : p=2*(h:Int)+1) (c : Census C N s) (r : Census T M t)
    {xs : List Int} (d : Split h C T xs) :
    let os := assembled hp eq c r
    (weights os).Perm xs ∧ count os flag=(s:Int)+t ∧
    count os exceptional=Fibre.total (span M) T ∧ ∀ o∈os, Pattern o := by
  obtain ⟨a,b,_⟩ := familyData c
  obtain ⟨u,v,w⟩ := familyData r
  obtain ⟨l,f,g⟩ := rowListData hp eq (family c) false
  obtain ⟨j,y,z⟩ := rowListData hp eq (family r) true
  dsimp only [assembled]
  refine ⟨?_,?_,?_,?_⟩
  · rw [List.perm_iff_count]
    intro m
    have e := d m
    rw [←a,←u,←straightHist hp eq,←bentHist hp eq,←combine,hitCount] at e
    omega
  · rw [combine,f,y,b,v]
  · rw [combine,g,z,w]
    simp
  · intro o m
    exact (List.mem_append.mp m).elim (l o) (j o)

/-- Explicit aggregate attainment under coefficient and central-capacity
hypotheses, without an assumed cycle decomposition of the weight list. -/
theorem realise (hp : 3 ≤ p) (eq : p=2*(h:Int)+1) (c : Census C N s) (r : Census T M t)
    {xs : List Int} (d : Split h C T xs) :
    ∃ os : List (Cycle p), (weights os).Perm xs ∧ count os flag=(s:Int)+t ∧
    count os exceptional=Fibre.total (span M) T ∧
    (∀ o∈os, Fits o (p+1) ∧ BoundedBy (p+1) (cyclic o.xs)) ∧
    count os Variation.total=2*(p-1)*((xs.length:Int)/p+Fibre.total (span M) T) := by
  obtain ⟨a,b,u,v⟩ := assembleData hp eq c r d
  obtain ⟨w,z⟩ := attain hp _ v
  exact ⟨assembled hp eq c r,a,b,u,w,by rw [z,u,orbitCount hp a]⟩

#print axioms unitReflect
#print axioms straightHist
#print axioms bentHist
#print axioms assembleData
#print axioms realise
end
end OPAC.Variation
