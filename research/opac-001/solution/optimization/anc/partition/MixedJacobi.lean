import MixedEuler

/-!
Finite truncations of the three factors with progressions q, z, q-z
and common difference q (in doubled units). No analytic limits occur.
The charge coordinates used for the crank support calculation give
the stabilization to the bilateral sum at every integer exponent.
-/
namespace OPAC.Dissect
noncomputable section
open Crank.Op (Triple State triples tripleND tripleMem tripleBound adj valid up down upSpec
  downSpec charge energy price rectTotal totalEq mulTotal sigmaAdd signedCancel)
open Mixed.Series (toggle toggleGood)
set_option maxHeartbeats 2000000

namespace Jacobi

theorem first (q z : Int) (k : Nat) (f : Series) :
    mulRun z q (k+1) f=mulRun (q+z) q k (mulAtom z f) := by
  induction k with
  | zero => simp [mulRun]
  | succ k ih =>
    rw [mulRun,ih,mulRun,show z+q*(↑(k+1):Int)=q+z+q*k by simp;grind]

theorem swap (q z a : Int) (k : Nat) (f : Series) :
    mulAtom a (mulRun z q k f)=mulRun z q k (mulAtom a f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [mulRun,mulRun,←ih]
    funext n
    simp only [mulAtom]
    rw [show n-a-(z+q*k)=n-(z+q*k)-a by omega];omega

theorem reg (q z : Int) (hq : 0<q) (hz : 0<z) (k : Nat) :
    regular (mulRun z q k unitS) := by
  induction k with
  | zero =>
    intro n h;simp [mulRun,unitS,show n≠0 by omega]
  | succ k ih =>
    intro n h
    have := Int.mul_nonneg (Int.le_of_lt hq) (show 0≤(k:Int) by omega)
    rw [mulRun,mulAtom,ih n h,ih _ (by omega)];rfl

theorem extend (q z : Int) (h : 0<z ∧ z<q) (k : Nat) (N : Int) (le : N≤k) :
    mulRun q q k (mulRun z q k (mulRun (q-z) q k unitS)) N =
    mulRun q q k (mulRun (q+z) q k (mulRun (q+ -z) q k (mulAtom z unitS))) N := by
  rw [show q+ -z=q-z by omega,←swap,←first]
  have e := runExpansion q 0 k
  simp only [Int.add_zero] at e
  rw [e,e]
  apply totalEq;intro x
  have g := reg q (q-z) (by omega) (by omega) k
  have w := Int.mul_nonneg (show 0≤q-1 by omega) (show 0≤(k:Int) by omega)
  have a : (k:Int)≤q*k := by grind
  have low : regular (mulRun z q k (mulRun (q-z) q k unitS)) := by
    clear e
    generalize he : mulRun (q-z) q k unitS=f at g ⊢
    clear he
    suffices u : ∀ l : Nat, regular (mulRun z q l f) from u k
    intro l;induction l with
    | zero => exact g
    | succ l ih =>
      intro n hn
      have := Int.mul_nonneg (show 0≤q by omega) (show 0≤(l:Int) by omega)
      rw [mulRun,mulAtom,ih n hn,ih _ (by omega)];rfl
  have pos := Int.mul_nonneg (show 0≤q by omega) (show 0≤(x.sum:Int) by omega)
  rw [act,act,mulRun,mulAtom,low (N-(q*x.sum+0*x.length)-(z+q*k)) (by omega),Int.sub_zero]

def wt (q z N : Int) (x : Triple) :=
  atN N (q*Crank.Op.energy x+z*charge x) (sigma (x.1.length+charge x))

theorem wtEq (q z N : Int) (u a b : Shape) :
    sigma u.length * (sigma a.length * (sigma b.length *
      mulAtom z unitS (N-(q*u.sum+0*u.length)-(q*a.sum+z*a.length)-(q*b.sum+ -z*b.length)))) =
    total [false,true] (fun s => wt q z N (u,a,b,s)) := by
  let t := (a.length:Int)-b.length
  have s : sigma t=sigma a.length*sigma b.length := by
    unfold sigma t;split <;> split <;> split <;> omega
  have e : charge (u,a,b,false)=t := by simp [charge,Bridge.T,Bridge.U,t]
  have h : charge (u,a,b,true)=t+1 := by simp [charge,Bridge.T,Bridge.U,t]
  have w : sigma 1= -1 := by decide
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,wt,e,h,
    Crank.Op.energy,mulAtom,sigmaAdd,s,w]
  rw [show N-(q*u.sum+0*u.length)-(q*a.sum+z*a.length)-(q*b.sum+ -z*b.length)=
     N-(q*((u.sum:Int)+a.sum+b.sum)+z*t) by unfold t;grind]
  rw [show N-(q*((u.sum:Int)+a.sum+b.sum)+z*t)-z=N-(q*((u.sum:Int)+a.sum+b.sum)+z*(t+1)) by grind]
  rw [←unitAt,←unitAt]
  grind

theorem expand (q z : Int) (h : 0<z ∧ z<q) (k : Nat) (N : Int) (le : N≤k) :
    mulRun q q k (mulRun z q k (mulRun (q-z) q k unitS)) N =
      total (triples k) (wt q z N) := by
  have e := runExpansion q 0 k
  simp only [Int.add_zero] at e
  rw [extend q z h k N le,e,triples,rectTotal]
  apply totalEq;intro u
  rw [act,runExpansion,mulTotal,rectTotal]
  apply totalEq;intro a
  rw [act,runExpansion,mulTotal,mulTotal,rectTotal]
  apply totalEq;intro b
  exact wtEq q z N u a b

theorem bound (q z : Int) (h : 0<z ∧ z<q) (N : Int) (k : Nat) (le : N≤k)
    (x : Triple) (g : adj x) (nz : wt q z N x≠0) :
    Crank.Op.energy x ≤ k := by
  have a : q*Crank.Op.energy x+z*charge x=N := by unfold wt atN at nz;grind
  have len := Beads.long g.2.2
  have width := widthSum x.2.2.1
  have pos : 0≤Crank.Op.energy x := by unfold Crank.Op.energy;omega
  have e : 0≤Crank.Op.energy x+charge x := by
    unfold Crank.Op.energy charge Bridge.T Bridge.U
    omega
  have v := Int.mul_nonneg (show 0≤q-z-1 by omega) pos
  have w := Int.mul_nonneg (show 0≤z by omega) e
  grind

def clearPair (x : State) := x.2.1=[] ∧ x.2.2=[]
instance (x : State) : Decidable (clearPair x) := by unfold clearPair;infer_instance

def swapPart (x : State) : State := (x.1,toggle x.2.1 x.2.2)
def stay (q z N : Int) (x : Triple) := if clearPair (up x) then wt q z N x else 0
def stateWt (q z N : Int) (y : State) :=
  atN N (q*price y+z*y.1) (sigma (y.2.1.length+y.1))

theorem stateEq (q z N : Int) (x : Triple) (g : adj x) :
    wt q z N x=stateWt q z N (up x) := by
  rw [wt,stateWt,(upSpec _ g).2.2]
  rcases x with ⟨u,a,b,s⟩;rfl

theorem paired (q z N : Int) (x : State) (g : valid x) (e : ¬clearPair x) :
    valid (swapPart x) ∧ ¬clearPair (swapPart x) ∧ swapPart (swapPart x)=x ∧
      stateWt q z N (swapPart x)= -stateWt q z N x := by
  rcases x with ⟨t,u,y⟩
  obtain ⟨su,v,r,b,p,w⟩ := toggleGood u y g.1 g.2 e
  have en : price (t,toggle u y)=price (t,u,y) := by simp only [price];omega
  have sg : sigma ((toggle u y).1.length+t)= -sigma (u.length+t) := by
    unfold sigma;split <;> split <;> omega
  exact ⟨⟨su,v⟩,w,by simp [swapPart,r],by simp only [swapPart,stateWt,en,sg,atN];split <;> omega⟩

theorem reduce (q z : Int) (h : 0<z ∧ z<q) (k : Nat) (N : Int) (le : N≤k) :
    total (triples k) (wt q z N) = total (triples k) (stay q z N) := by
  apply Int.sub_eq_zero.mp
  rw [totalSub]
  apply signedCancel _ (tripleND _) _ (fun x => down (swapPart (up x)))
  intro x hx nz
  have g := ((tripleMem _ _).mp hx).1
  have e : ¬clearPair (up x) := by intro a;simp [stay,a] at nz
  obtain ⟨v,r,_⟩ := upSpec _ g
  obtain ⟨u,w,t,c⟩ := paired q z N _ v e
  obtain ⟨d,y⟩ := downSpec _ u
  have b : wt q z N (down (swapPart (up x))) = -wt q z N x := by
    rw [stateEq _ _ _ _ d,y,c,stateEq _ _ _ _ g]
  have s : wt q z N (down (swapPart (up x)))≠0 := by
    simp only [stay,ite_eq_right e] at nz
    omega
  refine ⟨Crank.Op.tripleBound d (bound q z h N k le _ d s),by rw [y,t,r],?_⟩
  simp only [stay,y,ite_eq_right e,ite_eq_right w,b,Int.sub_zero]

def seed (a : Int) := down (a,[],[])
theorem seedGood (a : Int) : adj (seed a) ∧ up (seed a)=(a,[],[]) :=
  downSpec (a,[],[]) ⟨trivial,by simp [IsPart,Valid]⟩

theorem seedWeight (p r N a : Int) :
    stay (2*p*p) (2*p*r) N (seed a) = line p r N a := by
  obtain ⟨g,e⟩ := seedGood a
  have w : 2*p*p*tri a=p*p*Lattice.T a := by
    rw [show Lattice.T a=2*tri a from productEven a];grind
  rw [stay,stateEq _ _ _ _ g,e]
  simp [stateWt,clearPair,price,w,line]

theorem qz (p r : Int) (hp : 0<r ∧ r<p) : 0<2*p*r ∧ 2*p*r<2*p*p :=
  ⟨Int.mul_pos (by omega) hp.1,Int.mul_lt_mul_of_pos_left hp.2 (by omega)⟩

end Jacobi
open Jacobi (seed seedGood)
theorem jacProduct (p r : Int) (h : 0<r ∧ r<p) (N : Int) (k : Nat) (le : N≤k) :
    jacobi p r N = mulRun (2*p*p) (2*p*p) k
      (mulRun (2*p*r) (2*p*p) k (mulRun (2*p*p-2*p*r) (2*p*p) k unitS)) N := by
  have g := Jacobi.qz p r h
  rw [Jacobi.expand _ _ g k N le, Jacobi.reduce _ _ g k N le]
  rw [pull (triples k) (tripleND k) _ seed (fun x => (up x).1)
      (fun a => by simp [(seedGood a).2])]
  · unfold jacobi
    apply extEval;intro a;exact (Jacobi.seedWeight p r N a).symm
  · intro a nz
    obtain ⟨v,w⟩ := seedGood a
    rw [Jacobi.stay,w,ite_eq_left (by simp [Jacobi.clearPair])] at nz
    exact Crank.Op.tripleBound v (Jacobi.bound _ _ g N k le _ v nz)
  · intro x v nz
    have e : Jacobi.clearPair (up x) := by unfold Jacobi.stay at nz;grind
    have y : ((up x).1,([] : Shape),([] : Shape))=up x :=
      Prod.ext rfl (Prod.ext e.1.symm e.2.symm)
    rw [seed,y];exact (upSpec x ((tripleMem k x).mp v).1).2.1

#print axioms jacProduct
end
end OPAC.Dissect
