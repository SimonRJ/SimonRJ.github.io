import Slice
namespace OPAC.Cell
open Tiles.Tag
open Lattice (T Q D)
-- On a reduced interval there is a direct partner across its rank centre.
def pairF (k i m r : Int) :=
  if i < r then (i-k*m,m+1) else (i+k*(m-1),m-1)

theorem pairFgood (k i m r : Int) (p : 0 < k) (v : Intervals.reduced k m r i) :
    let y := pairF k i m r
    Intervals.reduced k y.2 r y.1 ∧ pairF k y.1 y.2 r=(i,m) ∧ y.2%2≠m%2 ∧
    (y.1-i)%k=0 ∧ k*T y.2+2*y.1=k*T m+2*i := by
  have a : k*(1-m)=k-k*m := by grind
  unfold Intervals.reduced at v
  have b : k*(m-1)=k*m-k := by grind
  simp only [pairF]
  by_cases g : i<r
  · simp only [ite_eq_left g,Intervals.reduced]
    rw [ite_eq_right (show ¬(i-k*m<r) by omega)]
    have h : i-k*m-i=k*(-m) := by grind
    rw [h,Int.mul_emod_right]
    have neg : m<0 := by
      by_cases h0 : 0≤m
      · have := Int.mul_nonneg (show 0≤k by omega) h0;omega
      · omega
    have l := Int.mul_nonneg (show 0≤k by omega) (show 0≤ -(m+1) by omega)
    unfold T;grind
  · simp only [ite_eq_right g,Intervals.reduced]
    rw [ite_eq_left (show i+k*(m-1)<r by omega)]
    rw [show i+k*(m-1)-i=k*(m-1) by omega,Int.mul_emod_right]
    unfold T;grind

-- k=2. The first coordinate of the lattice in the bilateral chart is n.
def chart (n j : Int) (plus : Bool) :=
  if j≥0 then h (if plus then hi else lo) (n-2*j) j false
  else h (if plus then lo else hi) (-n-2*j-1) j false

def terms (n j : Int) (plus : Bool) :=
  if plus then chart (n+1) j false
  else if n>2*j.natAbs then chart (n-1) j true
  else chart (2*((1-j).natAbs:Int)) (1-j) false

def rotate2 (x : Cell) : Cell :=
  match x with
  | h t a b _ => if b≥0 then terms (a+2*b) b (decide (t=hi))
     else terms (-a-2*b-1) b (decide (t=lo))
  | _ => x

theorem chartGood (n j : Int) (z : Bool) (q : 2*(j.natAbs:Int) ≤ n) :
    let y := chart n j z
    valid 2 y ∧ index y = (if z then n+1 else -n) ∧
    energy y=Lattice.E n j ∧ color y%2=(n+j+1)%2 ∧ rotate2 y=terms n j z := by
  cases z <;> unfold chart <;> split
  all_goals
    simp [valid,Tiles.legal,Tiles.cone,Tiles.family,Tiles.definite,index,Tiles.degree,
      energy,Tiles.height,color,Tiles.parity,rotate2,Lattice.E,Q] <;> grind

theorem fromChart (t : Tiles.Tag) (a b : Int) (d : Bool)
    (g : valid 2 (h t a b d)) :
    ∃ n j z, 2*(j.natAbs:Int) ≤ n ∧ h t a b d=chart n j z := by
  cases t <;> simp [valid,Tiles.legal,Tiles.family,Tiles.definite,Tiles.cone] at g
  · rcases g with ⟨rfl,⟨u,v⟩|⟨u,v⟩⟩
    · exact ⟨a+2*b,b,true,by omega,by simp [chart,v]⟩
    · exact ⟨-a-2*b-1,b,false,by omega,by simp [chart,show ¬ b≥0 by omega];omega⟩
  · rcases g with ⟨rfl,⟨u,v⟩|⟨u,v⟩⟩
    · exact ⟨a+2*b,b,false,by omega,by simp [chart,v]⟩
    · exact ⟨-a-2*b-1,b,true,by omega,by simp [chart,show ¬ b≥0 by omega];omega⟩

theorem twoBoundary (j : Int) : Lattice.E (2*(j.natAbs:Int)) j - 2*j.natAbs = T j := by
  by_cases e : j≥0
  · rw [show (j.natAbs:Int)=j by omega];exact (Lattice.two 0 j).2.1
  · rw [show (j.natAbs:Int)= -j by omega,show 2*(-j)= -2*j by grind]
    have := (Lattice.two 0 j).2.2;omega

theorem rotate2Spec (t : Tiles.Tag) (a b : Int) (d : Bool)
    (g : valid 2 (h t a b d)) :
    let x := h t a b d
    let y := rotate2 x
    valid 2 y ∧ rotate2 y=x ∧ color y%2≠color x%2 ∧
      (index y-index x)%2=0 ∧ energy y+index y=energy x+index x := by
  obtain ⟨n,j,z,hq,e⟩ := fromChart t a b d g
  rw [e]
  dsimp only
  obtain ⟨_,i,w,c',r⟩ := chartGood n j z hq
  rw [r,i,w,c']
  cases z
  · simp only [terms,Bool.false_eq_true,ite_false]
    split
    · obtain ⟨v,l,t',p,u⟩ := chartGood (n-1) j true (by omega)
      have y := (Lattice.two (n-1) j).1
      rw [show n-1+1=n by omega] at y
      simp only [l,t',p,u,terms,ite_true,Int.sub_add_cancel]
      exact ⟨v,True.intro,by omega,by omega,by omega⟩
    · have e' : n=2*(j.natAbs:Int) := by omega
      subst n
      obtain ⟨v,l,t',p,u⟩ := chartGood (2*((1-j).natAbs:Int)) (1-j) false (by omega)
      have y := twoBoundary (1-j)
      have q := twoBoundary j
      rw [Lattice.mirror] at y
      simp only [l,t',p,u,terms,Bool.false_eq_true,ite_false,gt_iff_lt,Int.lt_irrefl]
      rw [show 1-(1-j)=j by omega]
      exact ⟨v,rfl,by omega,by omega,by omega⟩
  · simp only [terms,ite_true]
    obtain ⟨v,l,t',p,u⟩ := chartGood (n+1) j false (by omega)
    have y := (Lattice.two n j).1
    simp only [l,t',p,u,terms,Bool.false_eq_true,ite_false]
    rw [ite_eq_left (show n+1>2*(j.natAbs:Int) by omega),Int.add_sub_cancel]
    exact ⟨v,rfl,by omega,by omega,by omega⟩

def rotate3 : Cell → Cell
| h c a b d => h c (-1-a) b d
| h dp a b d => h dp (-1-a) b d
| h qp a b d => h qp (-1-a) (-1-b) d
| x => x

theorem rotate3Spec (t : Tiles.Tag) (a b : Int) (d : Bool)
    (g : valid 3 (h t a b d)) (v : (index (h t a b d))%3≠0) :
    let x := h t a b d
    let y := rotate3 x
    valid 3 y ∧ rotate3 y=x ∧ color y%2≠color x%2 ∧
      (index y-index x)%3=0 ∧ 3*energy y+2*index y=3*energy x+2*index x := by
  cases t <;> simp [valid,Tiles.family,Tiles.legal,Tiles.definite,Tiles.cone,rotate3,index,
    Tiles.degree,energy,Tiles.height,D,Q,color,Tiles.parity] at * <;> grind

def half (k : Int) : Cell → Cell
| f i m d x => f (pairF k i m (rank x)).1 (pairF k i m (rank x)).2 d x
| h t a b d => if k=2 then rotate2 (h t a b d) else rotate3 (h t a b d)

theorem halfSpec (k : Int) (x : Cell) (v : valid k x)
    (g : k=2 ∨ k=3 ∧ index x%3≠0) :
    valid k (half k x) ∧ half k (half k x)=x ∧ color (half k x)%2≠color x%2 ∧
    (index (half k x)-index x)%k=0 ∧
    k*energy (half k x)+2*index (half k x) = k*energy x+2*index x := by
  cases x with
  | f i m d x =>
    obtain ⟨s,l,r⟩ := v
    obtain ⟨u,t,w,j,e⟩ := pairFgood k i m (rank x) (by omega) r
    simp only [half,t,valid,color,energy,index]
    exact ⟨⟨s,l,u⟩,True.intro,w,j,by grind⟩
  | h t a b d =>
    rcases g with rfl|⟨rfl,q⟩
    · have aux : ∀ y, (∃ l u w z, y=h l u w z) → half 2 y=rotate2 y := by
        rintro _ ⟨l,u,w,z,rfl⟩;rfl
      have lat : ∃ l u w z, rotate2 (h t a b d)=h l u w z := by
        unfold rotate2;split <;> unfold terms <;> split <;> try split
        all_goals unfold chart;repeat' split
        all_goals exact ⟨_,_,_,_,rfl⟩
      rw [aux _ ⟨_,_,_,_,rfl⟩,aux _ lat]
      obtain ⟨u,j,e,p,s⟩ := rotate2Spec _ _ _ _ v
      exact ⟨u,j,e,p,by omega⟩
    · have aux : half 3 (rotate3 (h t a b d))=rotate3 (rotate3 (h t a b d)) := by cases t <;> rfl
      rw [show half 3 (h t a b d) = rotate3 (h t a b d) from rfl,aux]
      exact rotate3Spec _ _ _ _ v q
#print axioms halfSpec
end OPAC.Cell
