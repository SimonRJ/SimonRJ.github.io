import FibrePaths
namespace OPAC
open PartitionDP PartitionDP.Mode CrankPath RankPath
theorem fixedScan (p : Word) : scan .fixed p ↔ swap p=p := by
  induction p with
  | nil => simp [scan,swap]
  | cons x p ih =>
    obtain ⟨a,b⟩ := x
    by_cases e : a=b
    · subst b;simpa [scan,swap] using ih
    simp [scan,swap,e,Ne.symm e]
theorem oneSide (p : Word) :
    (scan .fixed p ∧ ¬scan .first p ∧ ¬scan .first (swap p)) ∨
    (¬scan .fixed p ∧ scan .first p ∧ ¬scan .first (swap p)) ∨
    (¬scan .fixed p ∧ ¬scan .first p ∧ scan .first (swap p)) := by
  induction p with
  | nil => simp [scan,swap]
  | cons x p ih =>
    obtain ⟨a,b⟩ := x
    by_cases e : a=b
    · subst b;simpa [scan,swap] using ih
    simp [scan,swap,e,Ne.symm e,CrankPath.free];omega

def chooseMode (i : Nat) (p : Word) :=
  if i≠0 then Mode.free else if swap p=p then Mode.fixed else Mode.first
theorem orient (i : Nat) (p : Word) :
    ¬(i=0 ↔ chooseMode i p=Mode.free) ∧
    (scan (chooseMode i p) p ∨ (i=0 ∧ scan (chooseMode i p) (swap p))) := by
  have a := oneSide p
  unfold chooseMode
  by_cases e : i=0
  · subst i;by_cases b : swap p=p
    · simp [b,fixedScan]
    · have t : ¬scan .fixed p := fun w => b ((fixedScan p).mp w)
      simp [b];grind
  simp [e,CrankPath.free]

theorem fixedRank (x : Shape) (n a : Nat) (p : Word) (v : IsPart x)
    (s : x.sum=n) (e : RankPath.encode n x=(a,a)::p) :
    conjugate x=x ↔ scan .fixed p := by
  have l := RankPath.lengthBound x v
  have t := conjugation x v
  have m := RankPath.lengthBound _ t.1
  have y := RankPath.mirror n x v
  rw [e] at y
  have a1 := (RankPath.encodeSpec n _ n x v (by omega) (by omega)).2.1
  have a2 := (RankPath.encodeSpec n _ n _ t.1 (by omega) (by omega)).2.1
  rw [fixedScan]
  constructor
  · intro f;rw [f,e] at y;simpa [swap] using y.symm
  · intro f
    have u : swap ((a,a)::p)=(a,a)::p := by simpa [swap] using f
    rw [y,u,←e,a1] at a2;exact a2.symm

theorem fixedCrank (d : Crank.Data) (a : Nat) (p : Word) (h : d.ok)
    (e : pack d=frameOf a a p) : d.reflect=d ↔ scan .fixed p := by
  have z := Crank.Data.reflectSpec d h
  have y := CrankPath.mirror d
  rw [e] at y
  rw [fixedScan]
  have flipEq : flip (frameOf a a p)=frameOf a a p ↔ swap p=p := by
    clear e y
    induction p with
    | nil => simp [frameOf,CrankPath.flip,swap]
    | cons x p ih =>
      obtain ⟨i,j⟩ := x
      simp [frameOf,CrankPath.flip,swap] at *
      grind
  rw [←flipEq]
  constructor
  · intro f;rw [f,e] at y;exact y.symm
  · intro f
    have u := dataBack _ z.1
    rw [z.2.1,y,f,←e,dataBack _ h] at u;exact u.symm
#print axioms fixedRank
#print axioms fixedCrank
#print axioms orient
end OPAC
