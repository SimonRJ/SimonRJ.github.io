import CrankTelescope
import CrankJZDiff
/-! Positivity of denominator factors and the first residual term
at the smallest required crank. -/
namespace OPAC.Crank.JZ

theorem PPgrow (a b d : Nat) (l : 2≤d) (h : d≤b) (t : Int) :
    PP a b (t-d)≤PP a b t := by
  induction b generalizing t with
  | zero => omega
  | succ b ih =>
    by_cases e : d=b+1
    · subst d
      rw [PPright a b (by omega) t]
      have := PPpos a b t
      omega
    · have g := ih (by omega) t
      have u (k : Nat) : ∀ x : Int, x<k → PP a (b+1) (x-d)≤PP a (b+1) x := by
        induction k with
        | zero =>
          intro x c
          rw [PPlow _ _ (x-d) (by omega),PPlow _ _ _ (by omega)];omega
        | succ k ik =>
          intro x c
          have w := ih (by omega) x
          have v := ik (x-↑(b+1:Nat)) (by omega)
          rw [PPright a b (by omega) (x-d),PPright a b (by omega) x,
              show x-d-↑(b+1:Nat)=x-↑(b+1:Nat)-d by omega]
          omega
      exact u (t.toNat+1) t (by omega)

theorem bonusPositive (k m : Nat) (l : 1≤k) (h : 3≤m) (n : Int) : 0≤bonus k m n := by
  unfold bonus;dsimp only
  let t := n-delay k m
  have p := PPgrow (k+1) (k+m+1) (m-1) (by omega) (by omega) t
  rw [show t-↑(m-1:Nat)=t-m+1 by omega] at p
  have q := PPgrow (k+1) (k+m+1) 3 (by omega) (by omega) (t-m-k)
  rw [show ((3:Nat):Int)=3 by rfl] at q
  unfold t at *
  omega

theorem twoP (n : Int) (h : 0≤n) : P 2 n=if n%2=0 then 1 else 0 := by
  refine descend 2 (by decide) (fun i => P 2 i=if i%2=0 then 1 else 0) ?_ n h
  intro i a ih
  by_cases p : i<2
  · rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> decide
  have z : P 1 i=0 := by simp [P,block,unit,show i≠0 by omega]
  have q : P 2 (i-2)=_ := ih (by omega)
  rw [Pstep 1 (by decide),z,Int.zero_add]
  change P 2 (i-2)=_
  rw [q];split <;> split <;> omega

theorem evenFour (t : Int) (h : 0≤t) :
    P 4 t-P 4 (t-3)=if t%2=0 then t/4+1 else 0 := by
  refine descend 4 (by decide) (fun i => P 4 i-P 4 (i-3)=if i%2=0 then i/4+1 else 0) ?_ t h
  intro i a ih
  by_cases p : i<4
  · rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl <;> decide
  have g : P 4 (i-4)-P 4 (i-4-3)=_ := ih (by omega)
  have c : P 3 i=P 2 i+P 3 (i-3) := Pstep 2 (by decide) i
  have e : P 4 i=P 3 i+P 4 (i-4) := Pstep 3 (by decide) i
  have z : P 4 (i-3)=P 3 (i-3)+P 4 (i-3-4) := Pstep 3 (by decide) _
  rw [show i-3-4=i-4-3 by omega] at z
  rw [twoP _ a] at c
  split at g <;> split at c <;> split <;> omega

def first (t : Int) := PP 2 4 t-PP 2 4 (t-1)+PP 2 4 (t-3)-PP 2 4 (t-6)

theorem firstStep (t : Int) (h : 3≤t) : first (t-2)≤first t := by
  have g (i : Int) : PP 2 4 i=P 4 i+PP 2 4 (i-2) := PPstep 1 4 (by decide) i
  have w := evenFour (t-3) (by omega)
  rw [show t-3-3=t-6 by omega] at w
  have u : 0≤d 4 t+(P 4 (t-3)-P 4 (t-6)) := by
    by_cases l : t%2=0
    · have := dFourEven t (by omega) l
      split at w <;> omega
    · have := dFourBound t (by omega)
      split at w <;> omega
  unfold d at u
  unfold first
  rw [g t,g (t-1),g (t-3),g (t-6),show t-1-2=t-2-1 by omega,
    show t-3-2=t-2-3 by omega,show t-6-2=t-2-6 by omega]
  omega

theorem ppFirst (t : Int) (h : 9≤t) : 2≤first t := by
  refine descend 2 (by decide) (fun i => 9≤i → 2≤first i) ?_ t (by omega) h
  intro i a ih p
  by_cases g : 11≤i
  · exact Int.le_trans (ih (by omega) (by omega)) (firstStep i (by omega))
  rcases (show i=9 ∨ i=10 by omega) with rfl|rfl <;> decide +kernel

theorem bonusFirst (n : Int) (h : 130≤n) : 2≤bonus 1 2 n := by
  have q : delay 1 2=16 := by decide
  simp only [bonus,q,Int.natCast_succ,Int.natCast_zero,Int.zero_add]
  have a := ppFirst (n-16) (by omega)
  unfold first at a
  change 2≤PP 2 4 (n-16)-PP 2 4 (n-16-(1+1)+1)+PP 2 4 (n-16-(1+1)-1)-
    PP 2 4 (n-16-(1+1)-1-3)
  rw [show n-16-(1+1)+1=n-16-1 by omega,show n-16-(1+1)-1=n-16-3 by omega,
    show n-16-3-3=n-16-6 by omega]
  exact a
#print axioms bonusPositive
#print axioms bonusFirst
end OPAC.Crank.JZ
