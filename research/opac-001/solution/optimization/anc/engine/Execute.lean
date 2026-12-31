import Codec
namespace OPAC.Engine
open PartitionDP

def readInput (r : Bool) (n : Nat) (x : Shape) (t : Table) :=
  let p := raw r n x
  let z := orientPath r p
  let j := toIndex r n z.1.w z.1.mode t z.2.2
  (Place.mk z.1 z.2.1 j.1, chargeIn r n x + 4*p.length + j.2 + 1)

def budget (n : Nat) := envelope n + 4*(n+1) + (n+1)*actionCost n + cost n + 1

theorem readBound (r : Bool) (n : Nat) (x : Shape) (h : IsPart x) (s : x.sum=n) (big : 2≤n) :
    let a := readInput r n x (build r n n).1
    a.1.idx < (fibre r n a.1.key.w a.1.key.mode).length ∧ a.2≤budget n := by
  obtain ⟨ne,l,_,g,_⟩ := codec r n x h s big
  unfold readInput
  generalize e : raw r n x=p at *
  cases p with
  | nil => exact False.elim (ne rfl)
  | cons y p =>
    obtain ⟨a,b⟩ := y
    have v := oriented r n a b p ⟨x,h,s,e⟩ big
    obtain ⟨j,_,c,_⟩ := reverseTrip _ _ _ _ _ v
    dsimp only
    refine ⟨j,?_⟩
    unfold budget;omega

def writeOutput (r : Bool) (n : Nat) (t : Table) (a : Place) : Option Shape × Nat :=
  let c := rootSum r n a.key.w a.key.mode t
  if a.idx < c.1 then
    let p := fromIndex r n a.key.w a.key.mode t a.idx
    let d := emit r n (if a.rev then RankPath.swap p.1 else p.1)
    (some d.1,c.2+p.2+4*p.1.length+d.2+1)
  else (none,c.2+1)

def good (n : Nat) (y : Option Shape) := ∀ x, y=some x → IsPart x ∧ x.sum=n
theorem writeBound (r : Bool) (n : Nat) (big : 2≤n) (a : Place) :
    let y := writeOutput r n (build r n n).1 a
    good n y.1 ∧ y.2≤budget n ∧ (y.1≠none ↔ a.idx<(fibre r n a.key.w a.key.mode).length) := by
  obtain ⟨m,c⟩ := countRoots r n a.key.w a.key.mode
  unfold writeOutput
  dsimp only
  rw [m]
  split
  · rename_i h
    obtain ⟨e,_,t,_⟩ := roundTrip r n a.key.w a.key.mode a.idx h
    have v := validFibre a.key (List.mem_of_getElem? e)
    generalize fromIndex r n a.key.w a.key.mode (build r n n).1 a.idx=p at *
    have u : valid r n (if a.rev then RankPath.swap p.1 else p.1) := by
      split
      · exact flipValid v big
      · exact v
    obtain ⟨x,g,s,b⟩ := u
    obtain ⟨_,l,f,_,w⟩ := codec r n x g s big
    rw [b] at l f w
    have d : p.1.length≤n+1 := by split at l <;> simpa [RankPath.swap] using l
    dsimp only
    rw [f]
    refine ⟨by simpa [good] using And.intro g s,?_,by simp [h]⟩
    unfold budget;omega
  · rename_i h
    dsimp only
    exact ⟨by simp [good],by unfold budget;omega,by simp [h]⟩

def finish (r : Bool) (n : Nat) (t : Table) : Option Place → Option Shape × Nat
| none => (none,1)
| some a => writeOutput r n t a

def execute (r forward : Bool) (h : Nat) (x : Shape) :=
  let n := x.sum
  let t := build r n n
  let a := preload r n
  let b := deck a.1 n h
  let i := readInput r n x t.1
  let j := move h b.1 forward i.1
  let y := finish r n t.1 j.1
  (y.1,x.length+1+t.2+a.2+b.2+i.2+j.2+y.2)

def total (n : Nat) :=
  n+1+2*(states n+n*(states n*cost n))+(n+2)*cost n+setup n+2*budget n+4*(2*n+3)+3

theorem endToEnd (r forward : Bool) (h : Nat) (x : Shape) (v : IsPart x) (big : 2≤x.sum) :
    good x.sum (execute r forward h x).1 ∧ (execute r forward h x).2≤total x.sum := by
  let n := x.sum
  have len := RankPath.lengthBound _ v
  have u := (table r n n).2
  obtain ⟨e,t⟩ := histogram r n
  have l : (preload r n).1.length=n+2 := by rw [e];simp [keys]
  obtain ⟨d,b⟩ := built _ n h l
  have f := (readBound r n x v rfl big).2
  let i := (readInput r n x (build r n n).1).1
  let z := (deck (preload r n).1 n h).1
  have w := moveCost h z forward i
  change z.length=_ at d
  rw [d] at w
  have g : ∀ j, good n (finish r n (build r n n).1 j).1 ∧
      (finish r n (build r n n).1 j).2≤budget n := by
    intro j;cases j with
    | none => exact ⟨by simp [finish,good],by simp [finish,budget]⟩
    | some a =>
      have y := writeBound r n big a
      exact ⟨y.1,y.2.1⟩
  obtain ⟨q,o⟩ := g (move h z forward i).1
  refine ⟨q,?_⟩
  change x.length+1+(build r n n).2+(preload r n).2+(deck (preload r n).1 n h).2+
    (readInput r n x (build r n n).1).2+(move h z forward i).2+
    (finish r n (build r n n).1 (move h z forward i).1).2≤total n
  change x.length≤n at len
  unfold total;omega
#print axioms endToEnd
end OPAC.Engine
