import LatticeExit
import EndTable
namespace OPAC.Port
open Lattice (T)
set_option maxHeartbeats 1800000
abbrev Base := Int × Shape
abbrev EndPt := Base × EP
def base (N : Int) (b : Base) := b.1≤0 ∧ IsPart b.2 ∧ T b.1+2*b.2.sum=N
def residue (s : Bool) (t : Int) (b : Base) := (t-rank b.2)%p s
def ends (s : Bool) (N t : Int) (y : EndPt) :=
  base N y.1 ∧ y.2∈es s ∧ testE s (y.1.1%p s) (residue s t y.1) y.2=true
def endsC (s : Bool) (y : EndPt) := y.1.1+shade s y.2.1
def feed : EndPt ⊕ Lat → Path
| .inl ((m,x),z,d) => (z,.f (edgeI z.2.1.1 m (rank x) z.2.2) m d x)
| .inr (a,(_,i,j),l,e,t,d) => ((a,l,e),.h t i j d)
def read : Path → EndPt ⊕ Lat
| (z,.f _ m d x) => .inl ((m,x),z,d)
| ((a,l,e),.h t i j d) => .inr (a,(!Tiles.definite t,i,j),l,e,t,d)

theorem endEq (s : Bool) (N t m : Int) (x : Shape) (z : Decor) (d : Bool) :
    ends s N t ((m,x),z,d) ↔ path s N t (feed (.inl ((m,x),z,d))) := by
  have w (g : z∈decs s) := kinds ((memD s z.1 z.2.1 z.2.2).mp g)
  simp only [ends,base,eMem,testE,residue,path,feed,Cell.valid,Cell.energy,Cell.index,
    Intervals.reduced]
  by_cases g : z∈decs s
  · rcases w g with h|h|h <;> cases s <;> cases e : z.2.2 <;>
      simp [edgeI,h,p,g] <;> grind
  · simp [g]

theorem latEq (s : Bool) (N t : Int) (a : A) (q : Bool) (i j : Int) (l : L)
    (e : Bool) (u : Tiles.Tag) (d : Bool) :
    lat s N t (a,(q,i,j),l,e,u,d) ↔
    path s N t ((a,l,e),.h u i j d) ∧ q=(!Tiles.definite u) := by
  simp only [lat,localH,geo,Cell.rawP,hMem,fits,testH,path,memD,Cell.valid,Cell.energy,
    Cell.index,Tiles.legal,Tiles.height,add,decide_eq_true_eq]
  cases s <;> cases q <;> cases h : Tiles.definite u <;> simp [p] <;> grind

theorem equalShade (s : Bool) (a : A) (q : Bool) (i j : Int) (l : L)
    (e : Bool) (u : Tiles.Tag) (d : Bool) (h : q=(!Tiles.definite u)) :
    paint s ((a,l,e),.h u i j d)=latC s (a,(q,i,j),l,e,u,d) := by
  subst q
  cases u <;> simp [paint,Cell.color,shade,latC,localC,sign,Cell.rawC,Tiles.parity,Tiles.definite] <;> omega

def externalMatch (s : Bool) (N t : Int) :
    Match (Sum.elim (ends s N t) (lat s N t)) (Sum.elim (endsC s) (latC s)) := by
  refine transport _ _ _ _ feed read ?_ ?_ (boundary s N t)
  · rintro (⟨⟨m,x⟩,z,d⟩|⟨a,⟨q,i,j⟩,l,e,u,d⟩) v
    · exact ⟨⟨(endEq _ _ _ _ _ _ _).mp v,rfl⟩,rfl,rfl⟩
    · obtain ⟨w,h⟩ := (latEq s N t a q i j l e u d).mp v
      exact ⟨⟨w,trivial⟩,by simp [feed,read,h],congrArg (fun i => i%2) (equalShade s a q i j l e u d h)⟩
  · rintro ⟨⟨a,l,e⟩,y⟩ ⟨v,w⟩
    cases y with
    | f i m d x =>
      simp only [outer] at w;subst i
      exact ⟨(endEq _ _ _ _ _ _ _).mpr v,rfl⟩
    | h u i j d => exact ⟨(latEq _ _ _ _ _ _ _ _ _ _ _).mpr ⟨v,rfl⟩,rfl⟩

theorem smallBase (N : Int) : Small (base N) := by
  let r := N.natAbs+1
  refine ⟨(box r).flatMap fun m => (shapes r).map (Prod.mk m),?_⟩
  rintro ⟨m,x⟩ ⟨_,v,g⟩
  change T m+2*x.sum=N at g
  have := triangleBounds m
  exact List.mem_flatMap.mpr ⟨m,boxSpec (by omega) (by omega),List.mem_map.mpr
    ⟨x,shapesSpec v (by omega),rfl⟩⟩

theorem smallEnds (s : Bool) (N t : Int) : Small (ends s N t) := by
  have w : Small (fun z => z∈es s) := ⟨_,fun _ g => g⟩
  exact ((smallBase N).prod w).sub (fun _ g => ⟨g.1,g.2.1⟩)

theorem smallLat (s : Bool) (N t : Int) : Small (lat s N t) := by
  have a : Small (fun _ : A => True) := ⟨List.finRange 4,fun _ _ => List.mem_finRange _⟩
  have w : Small (fun z => z∈hs s true ∨ z∈hs s false) :=
    ⟨hs s true ++ hs s false,fun _ g => List.mem_append.mpr g⟩
  apply (a.prod ((geoSmall N).prod w)).sub
  rintro ⟨a,⟨q,i,j⟩,y⟩ ⟨g,l,_⟩
  exact ⟨trivial,g,by cases q;exact .inr l;exact .inl l⟩

set_option synthInstance.maxSize 512
instance (N : Int) (b : Base) : Decidable (base N b) := by unfold base;infer_instance
instance (s : Bool) (N t : Int) (x : EndPt) : Decidable (ends s N t x) := by unfold ends;infer_instance
instance (s : Bool) (N t : Int) (x : Lat) : Decidable (lat s N t x) := by unfold lat localH;infer_instance
local instance : DecidableEq (EndPt ⊕ Lat) := instDecidableEqOfLawfulBEq
def endMatch (s : Bool) (n t : Int) (h : good s n) :
    Match (ends s (2*(n+inc s)) t) (endsC s) :=
  dropRight _ _ _ _ (smallEnds _ _ _) (smallLat _ _ _) (externalMatch _ _ _) (latMatch s n t h)
#print axioms endMatch
end OPAC.Port
