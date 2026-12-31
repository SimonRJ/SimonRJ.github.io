import DissectGen
import CrankSupportTriple

/-!
Realize Euler's pentagonal series by coefficient stabilization of
finite products. mulRun a b k multiplies a series by the factors
1-q^(a+b*j), j=0,...,k-1. Exponents here are in doubled units.
-/
namespace OPAC.Dissect
noncomputable section
open Crank.Op (subsets subMem subND totalEq totalNeg signedCancel sigmaAdd mulTotal)
set_option maxHeartbeats 1500000

def mulAtom (q : Int) (f : Series) : Series := fun n => f n - f (n-q)
def mulRun (a b : Int) : Nat → Series → Series
| 0,f => f
| k+1,f => mulAtom (a+b*k) (mulRun a b k f)

def act (q z : Int) (f : Series) (N : Int) (u : Shape) :=
  sigma u.length * f (N-(q*u.sum+z*u.length))

theorem runExpansion (q z : Int) (k : Nat) (f : Series) (N : Int) :
    mulRun (q+z) q k f N = total (subsets k) (act q z f N) := by
  induction k generalizing N with
  | zero => simp [mulRun,subsets,total,act,sigma]
  | succ k ih =>
    rw [mulRun,mulAtom,ih,ih,subsets]
    have e : (act q z f N ∘ List.cons (k+1)) =
        (fun x => -act q z f (N-(q+z+q*k)) x) := by
      funext x
      simp only [Function.comp_apply,act,List.length_cons,List.sum_cons,Int.natCast_add,
        Int.natCast_one,sigmaAdd]
      have h : sigma 1= -1 := by decide
      rw [h,show N-(q*((k:Int)+1+x.sum)+z*((x.length:Int)+1)) =
        N-(q+z+q*k)-(q*x.sum+z*x.length) by grind]
      grind
    simp only [total,List.map_append,List.map_map,List.sum_append,e]
    have := totalNeg (subsets k) (act q z f (N-(q+z+q*k)))
    unfold total at this
    omega

theorem unitAt (N a s : Int) : s*unitS (N-a) = atN N a s := by
  unfold unitS atN
  split <;> split <;> grind

namespace Euler
def wt (p N : Int) (u : Shape) := atN N (2*p*p*u.sum) (sigma u.length)
def fixed (p N : Int) (u : Shape) := if Franklin.flip u=u then wt p N u else 0

theorem bound (p : Int) (hp : 0<p) (N : Int) (k : Nat) (le : N≤k) (u : Shape)
    (g : wt p N u≠0) : u.sum ≤ k := by
  have z := Int.mul_pos (show 0<2*p by omega) hp
  have q := Int.mul_nonneg (show 0≤2*p*p-1 by omega) (show 0≤(u.sum:Int) by omega)
  have e : 2*p*p*u.sum=N := by unfold wt atN at g;grind
  grind

theorem fixedTotal (p : Int) (hp : 0<p) (N : Int) (k : Nat) (le : N≤k) :
    total (subsets k) (wt p N) = total (subsets k) (fixed p N) := by
  apply Int.sub_eq_zero.mp
  rw [totalSub]
  apply signedCancel _ (subND _) _ Franklin.flip
  intro x hx nz
  obtain ⟨v,t,b,c⟩ := Franklin.involution ((subMem _ _).mp hx).1
  have q : Franklin.flip x≠x := by intro a;simp [fixed,a] at nz
  have r : Franklin.flip (Franklin.flip x)≠Franklin.flip x := by rw [t];exact Ne.symm q
  have g : wt p N x≠0 := by simpa [fixed,q] using nz
  have s := bound p hp N k le x g
  have y := widthSum (Franklin.flip x)
  refine ⟨(subMem _ _).mpr ⟨v,by omega⟩,t,?_⟩
  rw [ite_eq_right q] at c
  simp only [fixed,ite_eq_right q,ite_eq_right r,wt,atN,b,Int.sub_zero]
  unfold sigma
  repeat' split <;> omega

theorem fixedPent (p N a : Int) :
    fixed p N (Franklin.pent a) = atN N (p*p*pent a) (sigma a) := by
  obtain ⟨_,g,_,w,b⟩ := Franklin.pentSpec a
  have e : 2*Franklin.pentWeight a=pent a := by
    have t := productEven a
    have v : 3*a*a+a=2*(3*tri a+2*a) := by grind
    have u : pent a=3*a*a+a := by unfold pent;grind
    unfold Franklin.pentWeight;omega
  rw [fixed,ite_eq_left g,wt,w,show 2*p*p*Franklin.pentWeight a=p*p*pent a by rw [←e];grind]
  simp [sigma,b]
end Euler

theorem pentProduct (p : Int) (hp : 0<p) (N : Int) (k : Nat) (le : N≤k) :
    pentSeries p N = mulRun (2*p*p) (2*p*p) k unitS N := by
  have e := runExpansion (2*p*p) 0 k unitS N
  simp only [Int.add_zero] at e
  have u : act (2*p*p) 0 unitS N=Euler.wt p N := by
    funext x;simp only [act,Int.zero_mul,Int.add_zero,unitAt,Euler.wt]
  rw [e,u]
  rw [Euler.fixedTotal p hp N k le, pull _ (subND k) (Euler.fixed p N)
    Franklin.pent Franklin.index (fun a => (Franklin.pentSpec a).2.2.1)]
  · unfold pentSeries gen
    apply extEval;intro a;simp [Euler.fixedPent]
  · intro a h
    obtain ⟨v,g,_⟩ := Franklin.pentSpec a
    rw [Euler.fixed,ite_eq_left g] at h
    exact (subMem _ _).mpr ⟨v,Nat.le_trans (widthSum _) (Euler.bound p hp N k le _ h)⟩
  · intro x v h
    have q : Franklin.flip x=x := by unfold Euler.fixed at h;grind
    have y := (Franklin.involution ((subMem _ _).mp v).1).2.2.2
    rw [ite_eq_left q] at y;exact y

#print axioms pentProduct
end
end OPAC.Dissect
