import CrankSupportList

/-!
Prove the restriction on the Jacobi product as an operator. A strict
triple together with its zero-bead bit has charge t. After changing to
charge coordinates, cancel a strict and an ordinary partition by the
toggle used for the mixed products. On the surviving terms pair t and
1-t, under an explicit equality hypothesis on the shifted input row.
-/
namespace OPAC.Crank.Op
open Beads (Strict)
open Dissect (total sigma)
open Mixed.Series (toggle toggleGood)
open Bridge (T)
set_option maxHeartbeats 1500000

abbrev Triple := Shape × Shape × Shape × Bool
abbrev State := Int × Shape × Shape

def triples (k : Nat) := rect (subsets k) (rect (subsets k) (rect (subsets k) [false,true]))
def adj (x : Triple) := Strict x.1 ∧ Strict x.2.1 ∧ Strict x.2.2.1
def energy (x : Triple) := (x.1.sum:Int)+x.2.1.sum+x.2.2.1.sum
def charge (x : Triple) := T x.2.1 x.2.2.1 x.2.2.2
def valid (y : State) := Strict y.2.1 ∧ IsPart y.2.2
def price (y : State) := (y.2.1.sum:Int)+y.2.2.sum+tri y.1
def up : Triple → State
| (u,a,b,s) => (T a b s,u,Beads.read b (Bridge.addZero a s))
def down : State → Triple
| (t,u,y) =>
  let z := Beads.encode t y
  (u,(Bridge.strip z.1).1,z.2,(Bridge.strip z.1).2)

theorem upSpec (x : Triple) (g : adj x) :
    valid (up x) ∧ down (up x)=x ∧ price (up x)=energy x := by
  rcases x with ⟨u,a,b,s⟩
  obtain ⟨su,sa,sb⟩ := g
  obtain ⟨h,_,q⟩ := Bridge.packGood _ s sa
  obtain ⟨v,w⟩ := Beads.backward _ _ h sb
  have p := (Beads.forward ((Bridge.addZero a s).length-(b.length:Int)) _ v).weight
  rw [w] at p
  have e := (Bridge.addStats a s).2
  simp only [up,down,valid,price,energy,Bridge.tEq,Bridge.U,w,q]
  exact ⟨⟨su,v⟩,trivial,by simp only at p;omega⟩

theorem downSpec (z : State) (g : valid z) : adj (down z) ∧ up (down z)=z := by
  rcases z with ⟨t,u,y⟩
  obtain ⟨su,v⟩ := g
  have w := Beads.forward t y v
  obtain ⟨sa,e⟩ := Bridge.unpackGood _ w.s
  simp only [up,down,adj,Bridge.tEq,Bridge.U,e,w.charge,w.back]
  exact ⟨⟨su,sa,w.h⟩,trivial⟩

theorem tripleND (k : Nat) : (triples k).Nodup :=
  rectND (subND _) (rectND (subND _) (rectND (subND _) (by decide)))

theorem tripleMem (k : Nat) (x : Triple) :
    x∈triples k ↔ adj x ∧ width x.1≤k ∧ width x.2.1≤k ∧ width x.2.2.1≤k := by
  rcases x with ⟨u,a,b,s⟩
  cases s <;> simp [triples,adj,rectMem,subMem] <;> grind

theorem tripleBound {k : Nat} {x : Triple} (g : adj x) (a : energy x ≤ k) :
    x∈triples k := by
  apply (tripleMem k x).mpr
  have := widthSum x.1
  have := widthSum x.2.1
  have := widthSum x.2.2.1
  unfold energy at a
  exact ⟨g,by omega,by omega,by omega⟩

def wt (z : Int) (f : S) (n i : Int) (x : Triple) :=
  sigma (x.1.length+charge x) * f (n-energy x) (i-z*charge x)

theorem wtEq (z : Int) (f : S) (n i : Int) (u a b : Shape) :
    sigma u.length * (sigma a.length * (sigma b.length *
      atom z 0 f (n-u.sum-a.sum-b.sum) (i-0*u.length-z*a.length-(-z)*b.length))) =
    total [false,true] (fun s => wt z f n i (u,a,b,s)) := by
  let t := (a.length:Int)-b.length
  have s : sigma t=sigma a.length*sigma b.length := by
    unfold sigma t;split <;> split <;> split <;> omega
  have e : charge (u,a,b,false)=t := by simp [charge,T,Bridge.U,t]
  have h : charge (u,a,b,true)=t+1 := by simp [charge,T,Bridge.U,t]
  have w : sigma 1= -1 := by decide
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,wt,e,h,
    energy,atom,sigmaAdd,s,w]
  rw [show i-0*u.length-z*a.length-(-z)*b.length=i-z*t by unfold t;grind,
      show i-z*t-z=i-z*(t+1) by grind,
      show n-u.sum-a.sum-b.sum=n-((u.sum:Int)+a.sum+b.sum) by omega]
  grind

theorem tripleExpand (z : Int) (k : Nat) (f : S) (n i : Int) :
    atom z 0 (E 0 k (E z k (E (-z) k f))) n i = total (triples k) (wt z f n i) := by
  rw [swapAtom,swapAtom,swapAtom,expansion,triples,rectTotal]
  apply totalEq;intro u
  rw [action,expansion,mulTotal,rectTotal]
  apply totalEq;intro a
  rw [action,expansion,mulTotal,mulTotal,rectTotal]
  apply totalEq;intro b
  exact wtEq z f n i u a b

def move : State → State
| (t,u,y) => if u=[] ∧ y=[] then (1-t,u,y) else (t,toggle u y)

def sw (z : Int) (f : S) (n i : Int) (x : State) :=
  sigma (x.2.1.length+x.1) * f (n-price x) (i-z*x.1)
def tie (z : Int) (f : S) (n i : Int) :=
  ∀ t : Int, f (n-tri t) (i-z*t)=f (n-tri t) (i-z*(1-t))

theorem swEq (z : Int) (f : S) (n i : Int) (x : Triple) (g : adj x) :
    wt z f n i x=sw z f n i (up x) := by
  rw [wt,sw,(upSpec _ g).2.2]
  rcases x with ⟨u,a,b,s⟩;rfl

theorem moved {z n i : Int} {f : S} (h : tie z f n i) (x : State) (g : valid x) :
    valid (move x) ∧ move (move x)=x ∧ price (move x)=price x ∧
      sw z f n i (move x)= -sw z f n i x := by
  rcases x with ⟨t,u,y⟩
  by_cases e : u=[] ∧ y=[]
  · obtain ⟨rfl,rfl⟩ := e
    have q : tri (1-t)=tri t := by
      have := Lattice.mirror t
      unfold tri;unfold Lattice.T at this;rw [this]
    have a : sigma (1-t)= -sigma t := by unfold sigma;split <;> split <;> omega
    simp [move,valid,Strict,IsPart,Valid,sw,price,q,a,h t];grind
  · obtain ⟨su,v,r,b,p,w⟩ := toggleGood u y g.1 g.2 e
    have q : move (t,u,y)=(t,toggle u y) := ite_eq_right e
    have back : move (t,toggle u y)=(t,u,y) := by
      simp only [move,ite_eq_right w,r]
    have en : price (t,toggle u y)=price (t,u,y) := by simp only [price];omega
    have sg : sigma ((toggle u y).1.length+t)= -sigma (u.length+t) := by
      unfold sigma;split <;> split <;> omega
    rw [q]
    exact ⟨⟨su,v⟩,back,en,by simp only [sw,en,sg,Int.neg_mul]⟩

theorem jacobiZero {z n i : Int} {f : S} (k : Nat) (h : tie z f n i)
    (hf : low f) (le : n ≤ k) :
    atom z 0 (E 0 k (E z k (E (-z) k f))) n i = 0 := by
  rw [tripleExpand]
  apply signedCancel _ (tripleND _) _ (fun x => down (move (up x)))
  intro x v nz
  have a := ((tripleMem _ _).mp v).1
  have b : energy x ≤ k := by
    by_cases e : energy x≤k
    · exact e
    · simp [wt,hf _ (show n-energy x<0 by omega)] at nz
  obtain ⟨g,r,w⟩ := upSpec _ a
  obtain ⟨q,t,l,s⟩ := moved h _ g
  obtain ⟨d,y⟩ := downSpec _ q
  have e := (upSpec _ d).2.2
  rw [y,l,w] at e
  exact ⟨tripleBound d (by omega),by rw [y,t,r],by rw [swEq _ _ _ _ _ d,y,s,swEq _ _ _ _ _ a]⟩

#print axioms jacobiZero
end OPAC.Crank.Op
