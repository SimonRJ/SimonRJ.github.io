import CrankSupportTriple

/-!
An Euler factor on the constant input has support 0,1,2 modulo five.
For a Jacobi triple the paired indices t and 1-t with 2t=1 modulo the
period give equal shifted rows. The remaining triangular residues are
0,1 modulo five and 0,1,3 modulo seven. Thus the indicated products
have constant output rows at 5m+4 and 7m+5 respectively.
-/
namespace OPAC.Crank.Op
open Dissect (sigma)
set_option maxHeartbeats 1500000

theorem pent5 (a : Int) :
    Franklin.pentWeight a%5=0 ∨ Franklin.pentWeight a%5=1 ∨ Franklin.pentWeight a%5=2 := by
  have even : 3*a*a+a=2*Franklin.pentWeight a := by
    have t := productEven a
    have g : 3*a*a+a=2*(3*tri a+2*a) := by grind
    unfold Franklin.pentWeight;omega
  have z : (3*a*a+a)%5=0 ∨ (3*a*a+a)%5=2 ∨ (3*a*a+a)%5=4 := by
    have e : (3*a*a+a)%5 = (((3%5*(a%5))%5*(a%5))%5+a%5)%5 := by
      rw [Int.add_emod,Int.mul_emod,Int.mul_emod 3 a]
    rw [e]
    have u : a%5=0 ∨ a%5=1 ∨ a%5=2 ∨ a%5=3 ∨ a%5=4 := by omega
    rcases u with h|h|h|h|h <;> rw [h] <;> decide
  omega

theorem tri5 (a : Int) :
    tri a%5=0 ∨ tri a%5=1 ∨ (2*a-1)%5=0 := by
  have z : 2*tri a%5=(a%5*((a-1)%5))%5 := by rw [←productEven,Int.mul_emod]
  have u : a%5=0 ∨ a%5=1 ∨ a%5=2 ∨ a%5=3 ∨ a%5=4 := by omega
  rcases u with h|h|h|h|h <;> rw [h] at z <;> omega

theorem tri7 (a : Int) :
    tri a%7=0 ∨ tri a%7=1 ∨ tri a%7=3 ∨ (2*a-1)%7=0 := by
  have z : 2*tri a%7=(a%7*((a-1)%7))%7 := by rw [←productEven,Int.mul_emod]
  have u : a%7=0 ∨ a%7=1 ∨ a%7=2 ∨ a%7=3 ∨ a%7=4 ∨ a%7=5 ∨ a%7=6 := by omega
  rcases u with h|h|h|h|h|h|h <;> rw [h] at z <;> omega

theorem euler5 (k : Nat) (f : S) (_hf : low f)
    (h0 : ∀ n : Int, n≠0 → ∀ i, f n i=0) (n : Int) (le : n≤k)
    (r : n%5=3 ∨ n%5=4) (i : Int) : E 0 k f n i=0 := by
  rw [expansion]
  apply signedCancel _ (subND k) _ Franklin.flip
  intro x g w
  obtain ⟨v,_⟩ := (subMem _ _).mp g
  have e : n=x.sum := by
    by_cases q : n=(x.sum:Int)
    · exact q
    · simp [action,h0 _ (show n-x.sum≠0 by omega)] at w
  obtain ⟨u,t,b,c⟩ := Franklin.involution v
  have m := widthSum (Franklin.flip x)
  refine ⟨(subMem _ _).mpr ⟨u,by omega⟩,t,?_⟩
  split at c
  · have p := (Franklin.pentSpec (Franklin.index x)).2.2.2.1
    rw [c] at p
    have := pent5 (Franklin.index x)
    omega
  · have a : sigma (Franklin.flip x).length= -sigma x.length := by
      unfold sigma;split <;> split <;> omega
    simp only [action,b,a,Int.zero_mul,Int.neg_mul]

theorem repeatPeriod {p : Int} {g : Int → Int} (h : ∀ a, g (a-p)=g a)
    (i : Int) (k : Nat) : g (i-p*k)=g i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show i-p*(↑(k+1):Int)=i-p*k-p by simp;grind,h,ih]

theorem congrRow {p : Int} {g : Int → Int} (h : ∀ a, g (a-p)=g a)
    (i j : Int) (e : (i-j)%p=0) : g i=g j := by
  obtain ⟨a,q⟩ := Int.dvd_of_emod_eq_zero e
  by_cases l : 0≤a
  · have w := repeatPeriod h i a.toNat
    rw [show (a.toNat:Int)=a by omega,←q,show i-(i-j)=j by omega] at w
    exact w.symm
  · have w := repeatPeriod h j (-a).toNat
    rw [show ((-a).toNat:Int)= -a by omega, Int.mul_neg,←q,show j- -(i-j)=i by omega] at w
    exact w

def K (z : Int) (k : Nat) (f : S) := E 0 k (E z k (E (-z) k f))

theorem difference {z n p : Int} {f : S} (k : Nat) (hf : low f) (hp : periodic p f)
    (le : n≤k) (a : Nat) (e : (1-z*a)%p=0)
    (h : ∀ t : Int, (2*t-1)%p≠0 → ∀ i j, f (n-tri t) i=f (n-tri t) j)
    (i : Int) : K z k f n i=K z k f n (i-1) := by
  have period := periodicE p 0 k (periodicE p z k (periodicE p (-z) k hp))
  have d (i : Int) : K z k f n (i-z)=K z k f n i := by
    have q : tie z f n i := by
      intro t
      by_cases v : (2*t-1)%p=0
      · apply congrRow (hp _)
        rw [show i-z*t-(i-z*(1-t))= -z*(2*t-1) by grind,Int.mul_emod,v];simp
      · exact h t v _ _
    have x := jacobiZero k q hf le
    change K z k f n i - K z k f (n-0) (i-z)=0 at x
    rw [Int.sub_zero] at x
    omega
  rw [←repeatPeriod d i a]
  apply congrRow (period n)
  rw [show i-z*a-(i-1)=1-z*a by omega];exact e

theorem support5 (k : Nat) (f : S) (hf : low f) (hp : periodic 5 f)
    (h0 : ∀ n : Int, n≠0 → ∀ i, f n i=0) (n : Int) (le : n≤k) (r : n%5=4) (i : Int) :
    E 0 k (E 2 k (E (-2) k (E 0 k f))) n i =
      E 0 k (E 2 k (E (-2) k (E 0 k f))) n (i-1) := by
  apply difference (z:=2) k (lowE _ _ hf) (periodicE _ _ _ hp) le 3 (by decide)
  intro t e a b
  have z := tri5 t
  have pos := (triangleBounds t).1
  have tr : Lattice.T t=2*tri t := productEven t
  have w := euler5 k f hf h0 (n-tri t) (by omega) (by omega)
  rw [w,w]

theorem inner7 (k : Nat) (f : S) (hf : low f) (hp : periodic 7 f)
    (h0 : ∀ n : Int, n≠0 → ∀ i, f n i=0) (n : Int) (le : n≤k)
    (r : n%7=2 ∨ n%7=4 ∨ n%7=5) (i : Int) :
    K 3 k f n i = K 3 k f n (i-1) := by
  apply difference k hf hp le 5 (by decide)
  intro t e a b
  have z := tri7 t
  have w := h0 (n-tri t) (by omega)
  rw [w,w]

theorem support7 (k : Nat) (f : S) (hf : low f) (hp : periodic 7 f)
    (h0 : ∀ n : Int, n≠0 → ∀ i, f n i=0) (n : Int) (le : n≤k) (r : n%7=5) (i : Int) :
    E 0 k (E 2 k (E (-2) k (E 0 k (E 3 k (E (-3) k f))))) n i =
      E 0 k (E 2 k (E (-2) k (E 0 k (E 3 k (E (-3) k f))))) n (i-1) := by
  have l : low (K 3 k f) := lowE _ _ (lowE _ _ (lowE _ _ hf))
  have p : periodic 7 (K 3 k f) := periodicE _ _ _ (periodicE _ _ _ (periodicE _ _ _ hp))
  apply difference (z:=2) k l p le 4 (by decide)
  intro t e a b
  have z := tri7 t
  have pos := (triangleBounds t).1
  have tr : Lattice.T t=2*tri t := productEven t
  have w := inner7 k f hf hp h0 (n-tri t) (by omega) (by omega)
  exact congrRow (p:=1) (g:=K 3 k f (n-tri t)) (fun x => (w x).symm) a b (by omega)

#print axioms support5
#print axioms support7
end OPAC.Crank.Op
