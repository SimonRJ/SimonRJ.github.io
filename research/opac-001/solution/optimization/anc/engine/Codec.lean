import DiagramCost
import Deck
namespace OPAC.Engine
open PartitionDP CrankPath RankPath Crank

def Key.mode (k : Key) := if k.w=0 then (if k.paired then Mode.first else Mode.fixed) else Mode.free
def raw (r : Bool) (n : Nat) (x : Shape) : Word :=
  if r then RankPath.encode n x else
  let f := pack (Data.encode x)
  (f.u,f.v)::f.left.zip f.right

def valid (r : Bool) (n : Nat) (p : Word) :=
  ∃ x : Shape, IsPart x ∧ x.sum=n ∧ raw r n x=p

theorem frameRaw {d : Data} (h : d.ok) (n : Nat) :
    raw false n d.rows=((pack d).u,(pack d).v)::(pack d).left.zip (pack d).right := by
  simp [raw,(Data.rowsSpec h).2.1]

theorem equalLen (d : Data) (h : d.ok) :
    (pack d).left.length=(pack d).right.length ∧ (pack d).left.length≤d.size := by
  have t := bounds d h
  unfold pack
  generalize fields d=z at *
  obtain ⟨u,v,a,b⟩ := z
  dsimp only at *
  rw [(inverse _ _ t.1).1,(inverse _ _ t.2.1).1]
  exact ⟨rfl,t.2.2.1⟩

theorem frameEq {d : Data} (h : d.ok) {a b : Nat} {p : Word}
    (e : ((pack d).u,(pack d).v)::(pack d).left.zip (pack d).right=(a,b)::p) :
    pack d=frameOf a b p := by
  have t := (equalLen d h).1
  generalize pack d=f at *
  cases f
  simp only [List.cons.injEq,Prod.mk.injEq] at e
  rw [←e.1.1,←e.1.2,←e.2]
  dsimp only at t; simp only [frameOf,List.map_fst_zip (Nat.le_of_eq t),List.map_snd_zip (Nat.le_of_eq t.symm)]

theorem zipSwap (a b : List Nat) : swap (a.zip b)=b.zip a := by
  induction a generalizing b with
  | nil => simp [swap]
  | cons i a ih => cases b <;> simp [swap] at * <;> apply ih

theorem flipValid {r : Bool} {n : Nat} {p : Word} (v : valid r n p) (big : 2≤n) :
    valid r n (swap p) := by
  obtain ⟨x,h,s,rfl⟩ := v
  cases r with
  | true =>
    have t := conjugation x h
    exact ⟨_,t.1,t.2.2.1.trans s,RankPath.mirror n x h⟩
  | false =>
    obtain ⟨g,_,b⟩ := Data.encodeSpec h (by omega)
    have z := Data.reflectSpec _ g
    have u := Data.rowsSpec z.1
    refine ⟨_,u.1,u.2.2.trans (z.2.1.trans (b.trans s)),?_⟩
    rw [frameRaw z.1,CrankPath.mirror]
    simp [raw,CrankPath.flip,swap]
    symm;apply zipSwap

theorem member {r : Bool} {n a b : Nat} {p : Word} (v : valid r n ((a,b)::p)) (big : 2≤n)
    (k : Key) (e : if r then a=b+k.w else b=a+k.w) (f : scan k.mode p) :
    (a,b)::p ∈ fibre r n k.w k.mode := by
  obtain ⟨x,h,s,t⟩ := v
  have y : ¬(k.w=0 ↔ k.mode=.free) := by unfold Key.mode;split <;> simp_all <;> split <;> simp
  cases r with
  | true => exact RankPath.revisit h n s p a b _ _ t y e f
  | false =>
    obtain ⟨g,_,u⟩ := Data.encodeSpec h (by omega)
    have l := CrankPath.revisit _ g a b p (frameEq g t) _ _ y e f
    rw [u,s] at l;exact l

def later : Word → Bool
| [] => false
| (a,b)::p => if a=b then later p else decide (b<a)

theorem laterScan (p : Word) : later p=true ↔ scan .first (swap p) := by
  induction p with
  | nil => simp [later,swap,scan]
  | cons x p ih =>
    obtain ⟨a,b⟩ := x
    by_cases e : a=b
    · subst b;simpa [later,swap,scan] using ih
    simp [later,swap,scan,e,Ne.symm e,CrankPath.free];omega

def orientPath (r : Bool) (q : Word) : Key × Bool × Word :=
  match q with
  | [] => (⟨0,false⟩,false,[])
  | (a,b)::p =>
    let w := if r then (a:Int)-b else (b:Int)-a
    let rev := decide (w<0 ∨ (w=0 ∧ later p))
    (⟨w.natAbs,decide (w=0 ∧ swap p≠p)⟩,rev,if rev then swap q else q)

theorem oriented (r : Bool) (n a b : Nat) (p : Word) (v : valid r n ((a,b)::p)) (big : 2≤n) :
    let z := orientPath r ((a,b)::p)
    z.2.2 ∈ fibre r n z.1.w z.1.mode := by
  let w := if r then (a:Int)-b else (b:Int)-a
  let k := Key.mk w.natAbs (decide (w=0 ∧ swap p≠p))
  have m : k.mode=chooseMode w.natAbs p := by
    by_cases e : w=0
    · by_cases c : swap p=p <;> simp [k,Key.mode,chooseMode,e,c]
    · have t : w.natAbs≠0 := by omega
      simp [k,Key.mode,chooseMode,t]
  have u := oneSide p
  have d := fixedScan p
  have l := laterScan p
  change (if decide (w<0 ∨ (w=0 ∧ later p)) then swap ((a,b)::p) else (a,b)::p) ∈ fibre r n k.w k.mode
  split
  · rename_i e
    simp only [decide_eq_true_eq] at e
    apply member (show valid r n ((b,a)::swap p) from flipValid v big) big k
    · change if r then b=a+w.natAbs else a=b+w.natAbs
      unfold w at *;split <;> split at e <;> simp_all <;> omega
    · rw [m];unfold chooseMode
      split
      · exact CrankPath.free _
      · grind
  · rename_i e
    simp only [decide_eq_true_eq] at e
    apply member v big k
    · change if r then a=b+w.natAbs else b=a+w.natAbs
      unfold w at *;split <;> split at e <;> simp_all <;> omega
    · rw [m];unfold chooseMode
      split
      · exact CrankPath.free _
      · grind

def emit (r : Bool) (n : Nat) (p : Word) : Shape × Nat :=
  if r then (RankPath.decode p,RankPath.emitCost p) else
  match p with
  | [] => ([],0)
  | (a,b)::q =>
    let d := restore n (frameOf a b q)
    (d.rows,joinWork d+CrankPath.charge d)

def chargeIn (r : Bool) (n : Nat) (x : Shape) :=
  if r then RankPath.readCost n x else splitWork x+CrankPath.charge (Data.encode x)
def envelope (n : Nat) := conversion n+2*(2+n*(4*n+6))+(2+n*(5*n+8))
theorem codec (r : Bool) (n : Nat) (x : Shape) (h : IsPart x) (s : x.sum=n) (big : 2≤n) :
    let p := raw r n x
    p≠[] ∧ p.length≤n+1 ∧ (emit r n p).1=x ∧
    chargeIn r n x≤envelope n ∧ (emit r n p).2≤envelope n := by
  cases r with
  | true =>
    obtain ⟨u,t,b⟩ := rankRoundTrip x n h s
    have l : ∀ q : Word, q.length≤area q := by
      intro q;induction q with
      | nil => simp
      | cons a q ih => cases a;simp [area];omega
    have z := l (RankPath.encode n x)
    simp only [raw,emit,chargeIn,envelope,ite_true]
    refine ⟨?_,by omega,u,by omega,by omega⟩
    intro e;rw [e,area] at t;omega
  | false =>
    obtain ⟨g,w,u⟩ := Data.encodeSpec h (by omega)
    obtain ⟨_,l,t⟩ := crankRoundTrip x h (by omega)
    have v := (equalLen _ g).2
    have e := frameEq g rfl
    have f := splitBound h
    have a := joinBound g
    rw [u,s] at a v
    rw [s] at f t
    simp [raw,emit,chargeIn,←e,show restore n (pack (Data.encode x))=Data.encode x by rw [←s,←u,dataBack _ g],w,envelope];omega

theorem validFibre {r : Bool} {n : Nat} {p : Word} (k : Key)
    (v : p ∈ fibre r n k.w k.mode) : valid r n p := by
  cases p with
  | nil =>
    obtain ⟨x,_,g⟩ := List.mem_flatMap.mp v
    split at g <;> simp at g
  | cons x p =>
    obtain ⟨a,b⟩ := x
    cases r with
    | true =>
      obtain ⟨u,s,_,e⟩ := RankPath.diagram p n _ a b _ v
      exact ⟨_,u,s,e⟩
    | false =>
      obtain ⟨u,s,_,e⟩ := CrankPath.diagram p n _ a b _ v
      have z := Data.rowsSpec u
      refine ⟨_,z.1,z.2.2.trans s,?_⟩
      rw [frameRaw u,e]
      simp only [frameOf]
      exact congrArg (List.cons (a,b)) (List.zip_of_prod (xs:=p) rfl rfl).symm
#print axioms oriented
#print axioms codec
#print axioms validFibre
end OPAC.Engine
