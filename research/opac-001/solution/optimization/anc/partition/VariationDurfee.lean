import Std

/-! Coefficients of the Durfee-square factors, with the square itself
removed. The order of arguments is square size, nonnegative rank, degree.
DZ is the first rank difference. CZ removes the reciprocal factors with
indices d+1 through 2d. TZ is the forward tail of CZ, normalized by
one additional factor with index 2d+1. -/
namespace OPAC.Durfee
abbrev G := Nat → Nat → Int
abbrev GZ := Nat → Int → Int
abbrev QSeq := Int → Int

def previous (U : GZ) (m : Nat) (n : Int) :=
  if m=0 then -U 0 n else U (m-1) n

def solveD (d : Nat) (V : GZ) (m : Nat) (n : Int) : Int :=
  if n<0 then 0 else
    V m n +
    (if m=0 then -solveD d V 0 (n-(d+1:Int)) else solveD d V (m-1) (n-(d+1:Int))) +
    solveD d V (m+1) (n-(d+1:Int)) - solveD d V m (n-2*(d+1:Int))
termination_by (n+1).toNat
decreasing_by all_goals omega

def DZ : Nat → GZ
 | 0 => fun m n => if m=0 ∧ n=0 then 1 else 0
 | d+1 => solveD d (DZ d)

def atomQ (a : Nat) (f : QSeq) : QSeq := fun n => f n-f (n-a)
def factorsQ (a : Nat) : Nat → QSeq → QSeq
 | 0,f => f
 | k+1,f => atomQ (a+k+1) (factorsQ a k f)
def rho (d : Nat) (f : QSeq) := factorsQ d d f
def CZ (d : Nat) (m : Nat) := rho d (DZ d m)

def TZ (d m : Nat) (n : Int) : Int :=
  if n<0 then 0 else
    CZ d m n-CZ d m (n-(2*d+1:Int))+TZ d (m+1) (n-(d+1:Int))
termination_by (n+1).toNat
decreasing_by omega

def D (d : Nat) : G := fun m n => DZ d m n
def C (d : Nat) : G := fun m n => CZ d m n
def T (d : Nat) : G := fun m n => TZ d m n

theorem lowD (d m : Nat) (n : Int) (v : n<0) : DZ d m n=0 := by
  cases d with
  | zero => simp [DZ,show n≠0 by omega]
  | succ d => rw [DZ,solveD,ite_eq_left v]

theorem zeroD (m : Nat) (n : Int) : DZ 0 m n=(if m=0 ∧ n=0 then 1 else 0) := rfl

theorem recD (d m : Nat) (n : Int) :
    DZ d m n = DZ (d+1) m n -
    (if m=0 then -DZ (d+1) 0 (n-(d+1:Int)) else DZ (d+1) (m-1) (n-(d+1:Int))) -
    DZ (d+1) (m+1) (n-(d+1:Int)) + DZ (d+1) m (n-2*(d+1:Int)) := by
  by_cases u : n<0
  · rw [lowD _ _ _ u,lowD _ _ _ u,lowD _ _ _ (by omega),lowD _ _ _ (by omega),
      lowD _ _ _ (by omega),lowD _ _ _ (by omega)]
    split <;> omega
  · rw [DZ.eq_2,solveD,ite_eq_right u]
    omega

theorem factorsLow (a k : Nat) (f : QSeq) (l : ∀ n, n<0 → f n=0) (n : Int) (u : n<0) :
    factorsQ a k f n=0 := by
  induction k generalizing n with
  | zero => exact l n u
  | succ k ih => rw [factorsQ,atomQ,ih _ u,ih _ (by omega)];rfl

theorem lowC (d m : Nat) (n : Int) (v : n<0) : CZ d m n=0 :=
  factorsLow d d _ (lowD d m) n v

theorem lowT (d m : Nat) (n : Int) (v : n<0) : TZ d m n=0 := by
  rw [TZ,ite_eq_left v]

theorem recT (d m : Nat) (n : Int) :
    TZ d m n-TZ d (m+1) (n-(d+1:Int)) = CZ d m n-CZ d m (n-(2*d+1:Int)) := by
  by_cases u : n<0
  · rw [lowT _ _ _ u,lowT _ _ _ (by omega),lowC _ _ _ u,lowC _ _ _ (by omega)]
  · rw [TZ,ite_eq_right u];omega

/-- Uniqueness of the coefficient recurrence with zero extension to
negative degrees. No convergence or truncation assumption is required. -/
theorem uniqueD (U : Nat → GZ)
    (low : ∀ d m n, n<0 → U d m n=0)
    (base : ∀ m n, U 0 m n=(if m=0 ∧ n=0 then 1 else 0))
    (step : ∀ (d m : Nat) (n : Int),
      U d m n = U (d+1) m n -
      (if m=0 then -U (d+1) 0 (n-(d+1:Int)) else U (d+1) (m-1) (n-(d+1:Int))) -
      U (d+1) (m+1) (n-(d+1:Int)) + U (d+1) m (n-2*(d+1:Int))) : U=DZ := by
  funext d
  induction d with
  | zero => exact funext fun m => funext fun n => base _ _
  | succ d ih =>
    suffices ∀ k : Nat, ∀ (m:Nat) (n:Int), n<k → U (d+1) m n=DZ (d+1) m n by
      exact funext fun m => funext fun n => this (n.toNat+1) m n (by omega)
    intro k
    induction k with
    | zero =>
      intro m n w
      rw [low _ _ _ (by omega),lowD _ _ _ (by omega)]
    | succ k ind =>
      intro m n w
      have u := step d m n
      rw [ih,ind 0 (n-(d+1:Int)) (by omega),ind (m-1) (n-(d+1:Int)) (by omega),
        ind (m+1) (n-(d+1:Int)) (by omega),ind m (n-2*(d+1:Int)) (by omega)] at u
      have z := recD d m n
      omega

#print axioms recD
#print axioms recT
#print axioms uniqueD
end OPAC.Durfee
