import CensusMatch
namespace OPAC.Engine
open OPAC.PartitionDP OPAC.Port
def reflectWord (s : Bool) (p : Word) := if s then RankPath.swap p else p
def active (k : Key) := k.w≠0 ∨ k.paired=true
def legal (r : Bool) (n : Nat) (a : Place) :=
  legalKey a.key ∧ (a.rev=true → active a.key) ∧ a.idx<(fibre r n a.key.w a.key.mode).length
def address (r : Bool) (n : Nat) (x : Shape) := (readInput r n x (build r n n).1).1
def output (r : Bool) (n : Nat) (a : Place) := (writeOutput r n (build r n n).1 a).1

theorem twiceSwap (p : Word) : RankPath.swap (RankPath.swap p)=p := by
  induction p with
  | nil => rfl
  | cons a p ih => cases a;simp [RankPath.swap] at *

theorem restoreWord (r : Bool) (p : Word) :
    reflectWord (orientPath r p).2.1 (orientPath r p).2.2=p := by
  cases p with
  | nil => rfl
  | cons a p =>
    cases a;unfold orientPath;dsimp only
    exact (show ∀ (b : Bool) (q : Word), reflectWord b (if b then RankPath.swap q else q)=q by intro b q;cases b <;> simp [reflectWord,twiceSwap]) _ _

theorem roundAddress (r : Bool) (n : Nat) (v : 2≤n) (x : Part n) :
    output r n (address r n x.val)=some x.val := by
  obtain ⟨a,b,p,e⟩ := pathCons r v x
  have m := oriented r n a b p ⟨x.val,x.property.1,x.property.2,e⟩ v
  obtain ⟨j,u,_,_⟩ := reverseTrip _ _ _ _ _ m
  have d := (codec r n x.val x.property.1 x.property.2 v).2.2.1
  unfold path at e
  rw [e] at d
  simp only [output,address,readInput,e,writeOutput,(countRoots _ _ _ _).1,ite_eq_left j,u]
  have t := restoreWord r ((a,b)::p)
  unfold reflectWord at t
  rw [t,d]

theorem reorient (r : Bool) (n : Nat) (v : 2≤n) (k : Key) (s : Bool)
    (u : legalKey k) (d : s=true → active k) (q : Word) (h : q∈fibre r n k.w k.mode) :
    orientPath r (reflectWord s q)=(k,s,q) := by
  obtain ⟨x,a,b,e⟩ := validFibre k h
  obtain ⟨i,j,p,t⟩ := pathCons r v ⟨x,a,b⟩
  have m := (acceptsIff r v ⟨x,a,b⟩ k i j p t).mp (by
    unfold accepts path;dsimp only;rw [e];exact h)
  unfold path at t;dsimp only at t
  rw [e] at t;rw [t] at h ⊢
  have w := rootWeight (k:=k) h
  have l := laterScan p
  have g := laterScan (RankPath.swap p)
  rw [twiceSwap] at g
  have f := fixedScan p
  have z := oneSide p
  have zz : RankPath.swap (RankPath.swap p)=RankPath.swap p ↔ RankPath.swap p=p := by
    rw [twiceSwap,eq_comm]
  have y : (if r then (j:Int)-i else (i:Int)-j)= -(k.w:Int) := by
    cases r <;> simp [score] at w ⊢ <;> omega
  change (if r then (i:Int)-j else (j:Int)-i)=↑k.w at w
  obtain ⟨kw,kp⟩ := k
  have sw : RankPath.swap ((i,j)::p)=(j,i)::RankPath.swap p := rfl
  cases s <;> simp only [reflectWord,↓reduceIte,Bool.false_eq_true,sw,orientPath,w,y,
    Int.natAbs_neg,Int.natAbs_natCast,Int.natCast_eq_zero,twiceSwap] at *
  all_goals
    unfold legalKey at u
    unfold active at d
    have z1 := m.2
    cases kp <;> by_cases x0 : kw=0 <;> simp [Key.mode,x0] at z1 u d ⊢ <;> (try grind)
  all_goals have sw2 : RankPath.swap ((j,i)::RankPath.swap p)=(i,j)::p := twiceSwap ((i,j)::p)
  all_goals rw [sw2];grind

theorem addressOutput (r : Bool) (n : Nat) (v : 2≤n) (a : Place) (u : legal r n a) :
    ∃ y : Part n, output r n a=some y.val ∧ address r n y.val=a := by
  obtain ⟨e,j,_,_⟩ := roundTrip r n _ _ _ u.2.2
  have m := List.mem_of_getElem? e
  let p := (fromIndex r n a.key.w a.key.mode (build r n n).1 a.idx).1
  have q : valid r n (reflectWord a.rev p) := by
    unfold reflectWord;split
    · exact flipValid (validFibre a.key m) v
    · exact validFibre a.key m
  obtain ⟨y,g,s,d⟩ := q
  have t := (codec r n y g s v).2.2.1
  rw [d] at t
  refine ⟨⟨y,g,s⟩,?_,?_⟩
  · simp only [output,writeOutput,(countRoots _ _ _ _).1,ite_eq_left u.2.2]
    exact congrArg some t
  · simp only [address,readInput,d,reorient r n v a.key a.rev u.1 u.2.1 p m]
    unfold p;rw [j]

theorem legalAddress (r : Bool) (n : Nat) (v : 2≤n) (x : Part n) : legal r n (address r n x.val) := by
  refine ⟨readLegal _ _ _ _,?_,(readBound _ _ _ x.property.1 x.property.2 v).1⟩
  obtain ⟨a,b,p,e⟩ := pathCons r v x
  unfold path at e
  simp only [address,readInput,e,orientPath,active,decide_eq_true_eq]
  have q := laterScan p
  have u := oneSide p
  have z := fixedScan p
  generalize (if r then (a:Int)-b else (b:Int)-a)=w
  intro h
  by_cases t : w=0
  · right;grind
  · left;omega
#print axioms roundAddress
#print axioms addressOutput
end OPAC.Engine
