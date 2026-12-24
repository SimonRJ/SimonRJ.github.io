import Groups
import Bridge
namespace OPAC
variable {X J : Type}

def combine (P : X → Prop) (c : X → Int) (label : X → J)
    (h : ∀ j, Match (fun x => P x ∧ label x=j) c) : Match P c := by
  let f (j : J) := (h j).run
  refine ⟨fun x => f (label x) x,?_⟩
  intro x v
  have g : P (f (label x) x) ∧ label (f (label x) x)=label x := (((h (label x)).spec) x ⟨v,rfl⟩).1
  have t := (((h (label x)).spec) x ⟨v,rfl⟩).2
  exact ⟨g.1,by rw [g.2];exact t.1,t.2⟩

namespace Cell
open Tiles.Tag
open Lattice (T Q D)
open Bridge (Raw)
open Intervals (shrink expand)
def allFirst (n : Int) : Match (fun x => valid 1 x ∧ energy x=n) color := by
  apply combine _ _ index
  intro i
  exact congrMatch (P:=slice 1 i n) (Q:=fun x => (valid 1 x ∧ energy x=n) ∧ index x=i) (d:=color) (by intro x; unfold slice;grind)
    (fun _ _ _ _ h => h) (first i n)

def rawP (cone : Bool) (n : Int) : Raw → Prop
| .f m j x => IsPart x ∧ m≤j ∧ j≤ -m ∧ T m+2*x.sum=n
| .d a b => if cone then Tiles.cone a b ∧ Q a b=n else D a b=n

def rawC (cone : Bool) : Raw → Int
| .f m _ _ => m
| .d a b => if cone then Tiles.parity q a b else a+b+1

theorem evenD (i : Int) : 2*Franklin.pentWeight i=3*i*i+i := by
  have q := productEven i
  have e : 3*i*i+i = 2*tri i+2*(i*i+i) := by rw [←q];grind
  unfold Franklin.pentWeight;omega

theorem bridgeEq (x : Raw) (n : Int) :
    rawP false n x ↔ Bridge.legal x ∧ 2*Bridge.energy x=n := by
  cases x with
  | f m j x =>
    have e := productEven m
    simp only [rawP,Bridge.legal,Bridge.energy,T]
    grind
  | d a b =>
    have u := evenD a;have v := evenD b
    simp [rawP,Bridge.legal,Bridge.energy,D];grind

def one : Raw → Cell
| .f m j x => f (rank x+j) m false x
| .d a b => h q a b false

def unpack : Cell → Raw
| f i m _ x => .f m (i-rank x) x
| h _ a b _ => .d a b

def rawMatch (b : Bool) (n : Int) : Match (rawP b n) (rawC b) := by
  cases b
  · refine ⟨Bridge.mate,?_⟩
    intro x v
    obtain ⟨u,e⟩ := (bridgeEq _ _).mp v
    obtain ⟨l,t,r,c⟩ := Bridge.signedBridge x u
    have cl : rawC false=Bridge.color := by funext y;cases y <;> rfl
    rw [cl]
    exact ⟨(bridgeEq _ _).mpr ⟨l,by rw [r,e]⟩,t,c⟩
  · apply transport _ _ _ _ one unpack _ _ (allFirst n)
    · intro x v
      cases x <;> simp [rawP,one,unpack,rawC,valid,Network.copies,Intervals.reduced,
        Tiles.family,Tiles.legal,Tiles.definite,energy,Tiles.height,color] at * <;> grind
    · rintro (⟨i,m,d,x⟩|⟨t,a,b,d⟩) g
      · simp [valid,Network.copies,Intervals.reduced,energy,one,unpack,rawP] at *;grind
      · cases t <;> simp [valid,Tiles.family,Tiles.legal,Tiles.definite,energy,Tiles.height,
          one,unpack,rawP] at * <;> grind

def lane : Cell → Bool
| f _ _ d _ => d
| h c _ _ d => d
| h qp _ _ _ => true
| _ => false

def raw3 : Cell → Raw
| f i m _ x => .f m (shrink (rank x) m i-rank x) x
| h _ a b _ => .d a b

def three (r : Int) (d : Bool) : Raw → Cell
| .f m j x => f (expand (rank x) m r (rank x+j)) m d x
| .d a b => if r=1 then h c a b d else if d then h qp a b false else h dp a b false

def isCone (r : Int) (d : Bool) := decide (r=2) && d

def flat (r n : Int) (hr : r=1 ∨ r=2) : Match (group 3 r n 0) color := by
  apply combine _ _ lane
  intro d
  apply transport _ _ _ _ raw3 (three r d) _ _ (rawMatch (isCone r d) n)
  · rintro (⟨i,m,l,x⟩|⟨t,a,b,l⟩) ⟨⟨v,g,w⟩,e⟩
    · change l=d at e
      subst l
      change (i-r)%3=0 at g
      have hv : i%3=r := by omega
      obtain ⟨p,q⟩ := Intervals.flatDown _ _ _ _ v.2.2 hv
      unfold Intervals.reduced at p
      simp only [raw3,rawP,three,rawC,color,show rank x + (shrink (rank x) m i - rank x)=shrink (rank x) m i by omega,q]
      simp only [energy] at w
      exact ⟨⟨v.2.1,by omega,by omega,by omega⟩,True.intro,True.intro⟩
    · cases t <;> simp [valid,Tiles.family,Tiles.legal,Tiles.definite,index,Tiles.degree,
        energy,Tiles.height,color,Tiles.parity,raw3,rawP,three,rawC,lane,isCone] at * <;> grind
  · rintro (⟨m,j,x⟩|⟨a,b⟩) v
    · obtain ⟨u,l,h,z⟩ := v
      have g : Intervals.reduced 1 m (rank x) (rank x+j) := by unfold Intervals.reduced;omega
      obtain ⟨p,q,e⟩ := Intervals.flatUp _ _ _ r g (by omega)
      simp [group,three,raw3,valid,index,energy,lane,Network.copies,p,e,u,z]
      omega
    · rcases hr with rfl|rfl <;> cases d <;>
        simp [rawP,isCone,group,three,raw3,valid,Tiles.family,Tiles.legal,Tiles.definite,
          index,Tiles.degree,energy,Tiles.height,lane] at * <;> grind
#print axioms flat
end Cell
end OPAC
