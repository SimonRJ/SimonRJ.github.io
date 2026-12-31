import MixedMultiplicity
import MixedConv
import DissectDivide

/-!
Transfer rank coefficients to Durfee multiplicities. A vector u of
length d contributes mass u = sum_{j=1}^d j u_j, and u.sum counts
its parts. seriesAt restricts to any chosen square size. On the
specialized series the two vectors and j≥0 therefore expand precisely
the denominators with powers x^r t^h (0≤h≤d) and x^(-r)t^h (1≤h≤d).
-/
namespace OPAC.Durfee
open Dissect
noncomputable section
open Classical
variable {X Y : Type}

theorem transferProper (P : X → Prop) (Q : Y → Prop) (w : X → Int) (v : Y → Int)
    (f : X → Y) (g : Y → X) (hp : properS P w)
    (back : ∀ y, Q y → P (g y) ∧ f (g y)=y ∧ w (g y)=v y) :
    properS Q v := by
  constructor
  · intro y h
    obtain ⟨u,_,e⟩ := back y h
    rw [←e];exact hp.1 _ u
  · intro N
    obtain ⟨l,h⟩ := hp.2 N
    refine ⟨l.map f,?_⟩
    rintro y ⟨a,b⟩
    obtain ⟨u,e,t⟩ := back y a
    exact List.mem_map.mpr ⟨g y,h _ ⟨u,by rw [t];exact b⟩,e⟩

theorem transferGen (P : X → Prop) (Q : Y → Prop) (w s : X → Int) (v t : Y → Int)
    (f : X → Y) (g : Y → X) (hp : properS P w)
    (go : ∀ x, P x → Q (f x) ∧ g (f x)=x)
    (back : ∀ y, Q y → P (g y) ∧ f (g y)=y ∧ w (g y)=v y ∧ s (g y)=t y) :
    gen P w s=gen Q v t := by
  funext N
  let l := enum (hp.2 N)
  have lm (x : X) : x∈l ↔ P x ∧ w x≤N := enumMem _ _
  have nd : l.Nodup := Pick.noRepeat _
  have fd : (l.map f).Nodup := by
    apply List.Pairwise.map _ (R:=fun a b => f a≠f b) (fun _ _ e => e)
    apply List.Pairwise.imp_of_mem _ nd
    intro x y hx hy ne eq
    apply ne
    rw [←(go x ((lm x).mp hx).1).2,eq,(go y ((lm y).mp hy).1).2]
  rw [evalGen P _ _ N l nd (fun x a => ((lm x).mp a).1)
      (fun x a e => (lm x).mpr ⟨a,Int.le_of_eq e⟩)]
  rw [evalGen Q _ _ N _ fd]
  · unfold total
    rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x a
    obtain ⟨h,r⟩ := go x ((lm x).mp a).1
    obtain ⟨_,_,e,b⟩ := back _ h
    rw [r] at e b
    simp [e,b]
  · intro y a
    obtain ⟨x,u,rfl⟩ := List.mem_map.mp a
    exact (go x ((lm x).mp u).1).1
  · intro y a b
    obtain ⟨u,e,c,_⟩ := back y a
    exact List.mem_map.mpr ⟨g y,(lm _).mpr ⟨u,by rw [c,b];exact Int.le_refl _⟩,e⟩

def series (s : Int → Int) :=
  gen valid (fun z => 2*(size z:Int)) (fun z => s (diff z))

theorem rankSeries (s : Int → Int) :
    gen IsPart (fun x => 2*(x.sum:Int)) (fun x => s (rank x))=series s := by
  apply transferGen _ _ _ _ _ _ encode decode partProper forward
  intro z h
  obtain ⟨g,e⟩ := backward _ h
  obtain ⟨_,w,t⟩ := stats _ h
  exact ⟨g,e,by rw [w],by rw [t]⟩

theorem ordinary (p i : Int) : ordinaryRank p i=series (fun r => Dissect.mono p r i) :=
  rankSeries (fun r => Dissect.mono p r i)

def seriesAt (d : Nat) (s : Int → Int) :=
  gen (fun z : Code => z.1.length=d ∧ z.2.length=d)
    (fun z => 2*((d*d+mass z.1+mass z.2:Nat):Int)) (fun z => s (diff z))

theorem fixedSquare (d : Nat) (s : Int → Int) :
    gen (fun x => IsPart x ∧ (encode x).1.length=d)
      (fun x => 2*(x.sum:Int)) (fun x => s (rank x))=seriesAt d s := by
  have hp : properS (fun x => IsPart x ∧ (encode x).1.length=d)
      (fun x => 2*(x.sum:Int)) := by
    refine ⟨fun x h => partProper.1 x h.1,fun N => (partProper.2 N).sub ?_⟩
    exact fun _ h => ⟨h.1.1,h.2⟩
  apply transferGen _ _ _ _ _ _ encode decode hp
  · rintro x ⟨g,l⟩
    obtain ⟨v,e⟩ := forward x g
    exact ⟨⟨l,(show (encode x).1.length=(encode x).2.length from v).symm.trans l⟩,e⟩
  · rintro z ⟨a,b⟩
    have h : valid z := a.trans b.symm
    obtain ⟨g,e⟩ := backward _ h
    obtain ⟨_,w,t⟩ := stats _ h
    exact ⟨⟨g,by rw [e,a]⟩,e,by rw [w,size,a],by rw [t]⟩

abbrev MarkedCode := Code × Int
def allowed (x : MarkedCode) := valid x.1 ∧ 0≤x.2
def monoEnergy (p r : Int) (x : MarkedCode) :=
  p*p*(2*(size x.1:Int))+2*p*r*(diff x.1+x.2)

def markedEncode (x : MockInput) : MarkedCode := (encode x.1,x.2)
def markedDecode (x : MarkedCode) : MockInput := (decode x.1,x.2)

theorem denominatorProper (p r : Int) (h : 0<r ∧ 2*r<p) :
    properS allowed (monoEnergy p r) := by
  apply transferProper _ _ _ _ markedEncode markedDecode (mockProper p r h)
  rintro z ⟨v,l⟩
  obtain ⟨g,e⟩ := backward _ v
  obtain ⟨_,w,t⟩ := stats _ v
  exact ⟨⟨g,l⟩,by simp [markedEncode,markedDecode,e],by simp [markedDecode,mockEnergy,monoEnergy,w,t]⟩

theorem denominator (p r : Int) (h : 0<r ∧ 2*r<p) (b : Bool) :
    mockSeries p r b = gen allowed (monoEnergy p r)
      (fun x => if b ∧ x.1.1.length=0 ∧ x.2=0 then 0 else 1) := by
  apply transferGen _ _ _ _ _ _ markedEncode markedDecode (mockProper p r h)
  · rintro x ⟨v,l⟩
    obtain ⟨g,e⟩ := forward _ v
    exact ⟨⟨g,l⟩,by simp [markedEncode,markedDecode,e]⟩
  · rintro z ⟨v,l⟩
    obtain ⟨g,e⟩ := backward _ v
    obtain ⟨_,w,t⟩ := stats _ v
    have nil : decode z.1=[] ↔ z.1.1.length=0 := by
      constructor
      · intro q;rw [q] at e;rw [←e];rfl
      · intro q
        have a := List.length_eq_zero_iff.mp q
        change z.1.1.length=z.1.2.length at v
        have c := List.length_eq_zero_iff.mp (v.symm.trans q)
        rw [decode,a,c];rfl
    exact ⟨⟨g,l⟩,by simp [markedEncode,markedDecode,e],
      by simp [markedDecode,mockEnergy,monoEnergy,w,t],by simp [mockMultiplicity,markedDecode,nil]⟩

#print axioms rankSeries
#print axioms fixedSquare
#print axioms denominator
#print axioms denominatorProper
end
end OPAC.Durfee
