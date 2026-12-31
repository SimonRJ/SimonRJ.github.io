import Inventory
namespace OPAC.Engine
open PartitionDP
def statistic (r : Bool) (x : Shape) := if r then rank x else (Crank.Data.encode x).load
def score (r : Bool) : Word → Int
| [] => 0
| (a,b)::_ => if r then (a:Int)-b else (b:Int)-a
def signed (rev : Bool) (w : Nat) : Int := if rev then -(w:Int) else w
def value (a : Place) := signed a.rev a.key.w
def deltaStep (f : Bool) : Int := if f then 1 else -1
def period (h : Nat) : Int := 2*(h:Int)+1

theorem rawWeight (r : Bool) (n : Nat) (x : Shape) (v : IsPart x) (big : 2≤n) :
    score r (raw r n x)=statistic r x := by
  cases r with
  | false =>
    simp only [raw,score,statistic,Bool.false_eq_true,↓reduceIte]
    cases Crank.Data.encode x with
    | core => rfl
    | edge u a b => cases b <;> simp [CrankPath.pack,CrankPath.fields,Crank.Data.load]
  | true =>
    cases n with
    | zero => omega
    | succ n =>
      cases x with
      | nil => rfl
      | cons a x =>
        simp [IsPart,Valid] at v
        simp [score,statistic,raw,RankPath.encode,rank];omega

theorem flipped (r : Bool) (p : Word) : score r (RankPath.swap p)= -score r p := by
  cases p with
  | nil => simp [score,RankPath.swap]
  | cons a p => cases a;cases r <;> simp [score,RankPath.swap] <;> omega

theorem label (w : Int) (b : Bool) :
    signed (decide (w<0 ∨ (w=0 ∧ b))) w.natAbs=w := by
  unfold signed;split <;> simp_all <;> omega

theorem readWeight (r : Bool) (n : Nat) (x : Shape) (v : IsPart x) (big : 2≤n) (t : Table) :
    value (readInput r n x t).1=statistic r x := by
  rw [←rawWeight r n x v big]
  simp only [readInput,value]
  cases raw r n x with
  | nil => rfl
  | cons y p => cases y;exact label _ (later p)

theorem rootWeight {r : Bool} {n : Nat} {p : Word} {k : Key} (v : p∈fibre r n k.w k.mode) :
    score r p=k.w := by
  cases p with
  | nil =>
    obtain ⟨x,_,g⟩ := List.mem_flatMap.mp v
    split at g <;> simp at g
  | cons y p =>
    obtain ⟨a,b⟩ := y
    obtain ⟨z,e,_⟩ := (fibreSpec _ _ _ _ _ _).mp v
    cases r <;> simp [root,score] at * <;> omega

theorem emitWeight (r : Bool) (n : Nat) (big : 2≤n) (p : Word) (v : valid r n p) :
    statistic r (emit r n p).1=score r p := by
  obtain ⟨x,h,s,rfl⟩ := v
  rw [(codec r n x h s big).2.2.1,rawWeight _ _ _ h big]

theorem writeWeight (r : Bool) (n : Nat) (big : 2≤n) (a : Place) (y : Shape)
    (e : (writeOutput r n (build r n n).1 a).1=some y) : statistic r y=value a := by
  simp only [writeOutput,(countRoots r n a.key.w a.key.mode).1] at e
  split at e
  · rename_i g
    obtain ⟨u,_,_,_⟩ := roundTrip r n _ _ _ g
    have m := List.mem_of_getElem? u
    have z := rootWeight (k:=a.key) m
    have t := validFibre a.key m
    simp only [Option.some.injEq] at e
    subst y
    unfold value signed
    split
    · rw [emitWeight _ _ big _ (flipValid t big),flipped,z]
    · rw [emitWeight _ _ big _ t,z]
  · contradiction

theorem congruent (h : Nat) (b : Block) (w : Int) :
    atWeight h b w % period h=w%period h := by
  let p := period h
  let j := w-b.i+h
  have a : (b.i+(j%p-h))%p=w%p := by
    rw [show b.i+(j%p-h)=b.i-h+j%p by omega,Int.add_emod_emod,show b.i-h+j=w by unfold j;omega]
  change (b.i+(if b.bent && j%p=0 then (h:Int)+1 else if b.bent && j%p=2*(h:Int) then -(h:Int)-1 else j%p-h))%p=_
  split
  · rename_i g;simp at g
    rw [show b.i+((h:Int)+1)=b.i+(j%p-h)+1*p by unfold p period at *;omega,Int.add_mul_emod_self_right];exact a
  · split
    · rename_i g;simp at g
      rw [show b.i+(-(h:Int)-1)=b.i+(j%p-h)+(-1)*p by unfold p period at *;omega,Int.add_mul_emod_self_right];exact a
    · exact a

theorem tagged (b : Block) (w : Int) (a : Nat) (r : Bool) :
    let t := canonical b w a
    signed (t.2.1 != r) t.1.w = if r then -w else w := by
  by_cases g : w=0
  · subst w;simp [canonical,signed]
  cases r <;> by_cases d : w<0 <;> simp [canonical,signed,d,g] <;> omega

theorem negCongr (p a b : Int) (v : a%p=b%p) : -a%p= -b%p := by
  rw [show -a=0-a by omega,show -b=0-b by omega,Int.sub_emod,Int.sub_emod 0 b,v]

theorem turnWeight (h : Nat) (l : List Block) (f : Bool) (x : Place) (b : Block) (j : Nat) :
    value (turn h l f x b j).1%period h=(value x+deltaStep f)%period h := by
  simp only [value,turn,target]
  rw [tagged]
  cases e : x.rev <;> cases f <;> simp [signed,deltaStep,congruent]
  · refine (negCongr _ _ _ (congruent h b _)).trans ?_
    congr 1;omega
  · refine (negCongr _ _ _ (congruent h b _)).trans ?_
    congr 1;omega

theorem advance (r f : Bool) (h : Nat) (x y : Shape) (v : IsPart x) (big : 2≤x.sum)
    (e : (execute r f h x).1=some y) :
    statistic r y%period h=(statistic r x+deltaStep f)%period h := by
  let n := x.sum
  let t := (build r n n).1
  let l := (deck (preload r n).1 n h).1
  let i := (readInput r n x t).1
  change (finish r n t (move h l f i).1).1=some y at e
  simp only [move] at e
  split at e
  · contradiction
  · rename_i b j _
    have z := writeWeight r n big (turn h l f i b j).1 y e
    rw [z,turnWeight,←readWeight r n x v big t]
#print axioms advance
end OPAC.Engine
