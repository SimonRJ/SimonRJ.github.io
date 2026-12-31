import Slice
namespace OPAC

def transposeN : Nat → Shape → Shape
| 0,_ => []
| k+1,x => if x=[] then [] else x.length::transposeN k (cut x)
def conjugate (x : Shape) := transposeN (width x) x

theorem widthCut {x : Shape} (v : IsPart x) : width (cut x) = width x-1 := by
  cases x with
  | nil => rfl
  | cons a l =>
    obtain ⟨p,_,t⟩ := v
    rw [cut]
    split
    · have h := (cap (cutSpec t).1).2
      change _ = a-1;omega
    · rfl

theorem conjStep {x : Shape} (v : IsPart x) (e : x≠[]) :
    conjugate x=x.length::conjugate (cut x) := by
  have pos : width x>0 := by
    cases x with
    | nil => contradiction
    | cons a l => exact v.1
  obtain ⟨k,t⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  unfold conjugate
  rw [t,transposeN,ite_eq_right e,widthCut v,t,Nat.succ_sub_one]

theorem cutTail {x : Shape} (v : IsPart x) : (cut x).tail=cut x.tail := by
  cases x with
  | nil => rfl
  | cons a xs =>
    have u : Valid a xs := v.2.2
    rw [cut]
    split
    · rename_i e
      have t := (cutSpec u).1
      change (cut xs).tail=cut xs
      cases q : cut xs with
      | nil => rfl
      | cons y l => rw [q] at t;simp [Valid] at t;omega
    · rfl

theorem conjAux (k : Nat) (x : Shape) (v : IsPart x) (w : width x=k) :
    IsPart (conjugate x) ∧ width (conjugate x)=x.length ∧
    (conjugate x).length=width x ∧ (conjugate x).sum=x.sum ∧
    cut (conjugate x)=conjugate x.tail := by
  induction k generalizing x with
  | zero =>
    have nil : x=[] := by
      cases x with
      | nil => rfl
      | cons a l => have p := v.1; change a=0 at w;omega
    subst x;exact ⟨trivial,rfl,rfl,rfl,rfl⟩
  | succ k ih =>
    have e : x≠[] := by intro h;rw [h] at w;simp [width] at w
    have wc : width (cut x)=k := by rw [widthCut v,w];omega
    obtain ⟨t,l,s,_⟩ := cutSpec (xs:=x) v
    obtain ⟨v',w',l',s',t'⟩ := ih (cut x) (cap t).1 wc
    have p := List.length_pos_iff.mpr e
    rw [conjStep v e]
    refine ⟨⟨p,Nat.le_refl _,mono (xs:=conjugate (cut x)) v' (by omega)⟩,rfl,?_,?_,?_⟩
    · rw [List.length_cons];omega
    · rw [List.sum_cons];omega
    · rw [cut,t',cutTail v]
      have u : IsPart x.tail := by
        cases x with
        | nil => contradiction
        | cons a xs => exact (cap v.2.2).1
      by_cases g : x.tail=[]
      · have := List.length_tail (l:=x)
        rw [g,List.length_nil] at this
        rw [ite_eq_left (by omega),g];rfl
      · have := List.length_pos_iff.mpr g
        rw [List.length_tail] at this
        rw [ite_eq_right (by omega),← List.length_tail,← conjStep u g]

theorem conjugation (x : Shape) (v : IsPart x) :
    IsPart (conjugate x) ∧ rank (conjugate x) = -rank x ∧
    (conjugate x).sum=x.sum ∧ conjugate (conjugate x)=x := by
  induction x with
  | nil => exact ⟨trivial,by decide,rfl,rfl⟩
  | cons a l ih =>
    obtain ⟨t,b,c,d,e⟩ := conjAux _ _ v rfl
    refine ⟨t,?_,d,?_⟩
    · change (width (conjugate (a::l)):Int)-(conjugate (a::l)).length =
        -((width (a::l):Int)-(a::l).length)
      omega
    · have u : IsPart l := (cap v.2.2).1
      have ne : conjugate (a::l) ≠ [] := by
        intro h; rw [h] at b;simp [width] at b
      rw [conjStep t ne,c,e]
      change a :: conjugate (conjugate l) = _
      rw [(ih u).2.2.2]

namespace Cell
open Tiles.Tag
def reflect : Cell → Cell
| f i m d x => f (2-i) m d (conjugate x)
| h c a b d => h c b a d
| h dp a b d => h dm a b d
| h dm a b d => h dp a b d
| h qp a b d => h qm a b d
| h qm a b d => h qp a b d
| x => x

theorem reflectSpec (i n : Int) (x : Cell) (g : slice 3 i n x) :
    slice 3 (2-i) n (reflect x) ∧ reflect (reflect x)=x ∧ color (reflect x)%2=color x%2 := by
  cases x with
  | f j m d x =>
    obtain ⟨⟨u,v,w⟩,e,z⟩ := g
    obtain ⟨t,r,s,h⟩ := conjugation _ v
    simp only [reflect,valid,slice,index,energy,color,r,s,h]
    exact ⟨⟨⟨u,t,(Intervals.invert ..).mp w⟩,by change j=i at e;omega,z⟩,by rw [show 2-(2-j)=j by omega],True.intro⟩
  | h t a b d =>
    cases t <;> simp [slice,valid,reflect,Tiles.family,index,Tiles.degree,energy,Tiles.height,
       Tiles.legal,Tiles.definite,color,Tiles.parity,Lattice.D] at * <;> grind

def reflection (i n : Int) (g : Solved 3 (2-i) n) : Solved 3 i n := by
  apply transport _ _ _ _ reflect reflect (reflectSpec i n) _ g
  intro y h
  obtain ⟨v,r,_⟩ := reflectSpec _ _ _ h
  rw [show 2-(2-i)=i by omega] at v
  exact ⟨v,r⟩
#print axioms conjugation
#print axioms reflection
end Cell
end OPAC
