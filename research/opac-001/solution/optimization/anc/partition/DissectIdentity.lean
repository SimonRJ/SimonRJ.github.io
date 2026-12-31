import DissectClosed
import MixedJacobi
import Main

/-! Exact coefficientwise statements of both rank dissections.
    rankCount p n i counts ordinary partitions of n by Dyson rank.
    The coordinates are coefficients of z^i minus that of z^0 modulo
    z^p - 1. Thus equality of these coordinates for every i is exactly
    equality modulo 1+z+...+z^(p-1). Internally N=2n records exponents
    in half-units. The product truncation used to evaluate any one
    coefficient is justified by pentProduct and jacProduct. -/

namespace OPAC.Dissect
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def rankCount (p : Int) (n : Nat) (i : Int) : Int :=
  ((Pick.unique (OPAC.parts n)).filter (fun x => decide (rank x%p=i))).length

theorem rankCountTotal (p i : Int) (n : Nat) :
    rankCount p n i = total (Pick.unique (OPAC.parts n))
     (fun x => if rank x%p=i then 1 else 0) := by
  unfold rankCount total
  generalize Pick.unique (OPAC.parts n) = l
  induction l with
  | nil => rfl
  | cons a l ih => by_cases v : rank a%p=i <;> simp [v,ih] <;> omega

theorem countEq (p : Nat) (h : p=5 ∨ p=7) (n : Nat) (i : Fin p) :
    rankCount p n i.val - rankCount p n 0 = ordinaryRank p i.val (2*n) := by
  rw [rankCountTotal,rankCountTotal,totalSub,ordinaryRank]
  let l := Pick.unique (OPAC.parts n)
  have m (x : Shape) : x ∈ l ↔ IsPart x ∧ x.sum=n := by
    simp [l,Port.partsEq]
  rw [evalGen _ _ _ _ l (Pick.noRepeat _) (fun x hx => ((m _).mp hx).1)
      (by intro x a b;rw [m];exact ⟨a,by omega⟩)]
  apply totalBy
  intro x hx
  have hs := ((m _).mp hx).2
  simp only [atN,hs,↓reduceIte,mono,e]
  rcases h with rfl | rfl <;> (repeat' split) <;> omega

-- Stabilized products P=(q^(p^2);q^(p^2))_infinity and j_r.
def Euler (p : Int) : Series :=
  fun N => mulRun (2*p*p) (2*p*p) N.toNat unitS N
def Jac (p r : Int) : Series :=
  fun N => mulRun (2*p*p) (2*p*p) N.toNat
     (mulRun (2*p*r) (2*p*p) N.toNat
       (mulRun (2*p*p-2*p*r) (2*p*p) N.toNat unitS)) N
def A (p r : Int) :=
   divide (Jac p r) (conv (Euler p) (Euler p))
def B (p r j k : Int) :=
   divide (Jac p r) (divide (Jac p j)
     (conv (Jac p k) (conv (Euler p) (Euler p))))

theorem prodEuler (p : Int) (h : 0<p) : Euler p=pentSeries p := by
  funext N;exact (pentProduct _ h _ _ (by omega)).symm
theorem prodJac (p r : Int) (h : 0<r ∧ r<p) : Jac p r=jacobi p r := by
  funext N;exact (jacProduct _ _ h _ _ (by omega)).symm
theorem Aeq (p r : Int) (h : 0<r ∧ r<p) : A p r=pureRatio p r := by
  unfold A;rw [prodJac _ _ h,prodEuler _ (by omega)];rfl
theorem Beq (p r j k : Int) (h : 0<r ∧ r<p) (u : 0<j ∧ j<p) (v : 0<k ∧ k<p) :
   B p r j k=mixedRatio p r j k := by
  unfold B;rw [prodJac _ _ h,prodJac _ _ u,prodJac _ _ v,prodEuler _ (by omega)];rfl

def rhs5 (n : Nat) (i : Int) : Int :=
  let N : Int := 2*n
  if n%5=0 then U 5 i*B 5 1 1 2 N + Z 5 2 2 i*mockSeries 5 1 true N
  else if n%5=1 then U 5 i*A 5 1 (N-2)
  else if n%5=2 then C 5 1 i*A 5 2 (N-4)
  else if n%5=3 then -C 5 1 i*B 5 2 2 1 (N-6) + Z 5 1 2 i*mockSeries 5 2 true (N+4)
  else 0

def rhs7 (n : Nat) (i : Int) : Int :=
  let N : Int := 2*n
  if n%7=0 then (C 7 1 i-U 7 i)*B 7 1 2 3 N + (2*U 7 i-C 7 1 i)*mockSeries 7 1 false N
  else if n%7=1 then U 7 i*A 7 1 (N-2)
  else if n%7=2 then C 7 1 i*B 7 3 1 2 (N-4) + (C 7 1 i-C 7 2 i)*mockSeries 7 3 true (N+10)
  else if n%7=3 then (U 7 i+C 7 2 i)*A 7 2 (N-6)
  else if n%7=4 then -C 7 2 i*A 7 3 (N-8)
  else if n%7=5 then 0
  else -(U 7 i+C 7 3 i)*B 7 2 3 1 (N-12) + (C 7 2 i-C 7 3 i)*mockSeries 7 2 true (N+2)

theorem rankDissection5 (n : Nat) (i : Fin 5) :
    rankCount 5 n i.val - rankCount 5 n 0 = rhs5 n i.val := by
  have eq := countEq 5 (by decide) n i
  simp at eq
  unfold rhs5
  dsimp only
  rw [eq, Aeq 5 1 (by decide),Aeq 5 2 (by decide),
    Beq 5 1 1 2 (by decide) (by decide) (by decide),
    Beq 5 2 2 1 (by decide) (by decide) (by decide)]
  split
  · simpa using p50 (2*n) i (by omega) (by omega)
  split
  · exact p51 _ _ (by omega) (by omega)
  split
  · exact p52 _ _ (by omega) (by omega)
  split
  · simpa using p53 (2*n) i (by omega) (by omega)
  exact zero5 _ _ (by omega) (by omega)

theorem rankDissection7 (n : Nat) (i : Fin 7) :
    rankCount 7 n i.val - rankCount 7 n 0 = rhs7 n i.val := by
  have eq := countEq 7 (by decide) n i
  simp at eq
  unfold rhs7
  dsimp only
  rw [eq,Aeq 7 1 (by decide),Aeq 7 2 (by decide),Aeq 7 3 (by decide),
    Beq 7 1 2 3 (by decide) (by decide) (by decide),
    Beq 7 3 1 2 (by decide) (by decide) (by decide),
    Beq 7 2 3 1 (by decide) (by decide) (by decide)]
  split
  · simpa using p70 (2*n) i (by omega) (by omega)
  split
  · exact p71 _ _ (by omega) (by omega)
  split
  · simpa using p72 (2*n) i (by omega) (by omega)
  split
  · exact p73 _ _ (by omega) (by omega)
  split
  · exact p74 _ _ (by omega) (by omega)
  split
  · exact zero7 _ _ (by omega) (by omega)
  simpa using p76 (2*n) i (by omega) (by omega)

#print axioms rankDissection5
#print axioms rankDissection7
