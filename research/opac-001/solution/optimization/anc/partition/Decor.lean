import Cross
namespace OPAC.Port
open Cell (valid energy color index)
open Network (bits everyBit)
open Lattice (T)
set_option maxHeartbeats 1500000
def p (s : Bool) : Int := if s then 7 else 5
def inc (s : Bool) : Int := if s then 3 else 1
def deg (s : Bool) : Nat := if s then 14 else 5
def good (s : Bool) (n : Int) := if s then n%7=5 else n%5=4
def bit (e : Bool) : Int := if e then 1 else 0
abbrev A := Fin 4
def power (s : Bool) (a : A) : Int := (if s then 0 else 1) + ((a.val+1)/2:Nat)
def neg (s : Bool) (a : A) : Int := power s a
-- k, exponent, external copy
abbrev L := Int × Int × Bool
def lanes : Bool → List L
| false => [(1,0,false),(1,1,false),(2,0,false)]
| true => [(1,4,false),(1,4,true),(1,5,false),(1,5,true),
            (2,3,false),(2,3,true),(2,4,false),(2,4,true),(2,5,false),(2,5,true),(3,0,false)]
def minus (s : Bool) (l : L) : Int := if s then (if l.1=1 then 1 else 0) else (if l.1=2 then 1 else 0)
theorem kinds {s : Bool} {l : L} (h : l ∈ lanes s) : l.1=1 ∨ l.1=2 ∨ l.1=3 := by
  cases s <;> simp [lanes] at h <;> grind
abbrev Decor := A × L × Bool
def decs (s : Bool) := (List.finRange 4).flatMap fun a => (lanes s).flatMap fun l =>
  bits.map fun e => (a,l,e)
theorem memD (s : Bool) (a : A) (l : L) (e : Bool) : (a,l,e)∈decs s ↔ l∈lanes s := by
  simp [decs,List.mem_finRange,everyBit]
def shade (s : Bool) (z : Decor) := neg s z.1 + minus s z.2.1 + bit z.2.2
def add (s : Bool) (z : Decor) := power s z.1 + z.2.1.2.1 + bit z.2.2
abbrev Path := Decor × Cell
def path (s : Bool) (N t : Int) (x : Path) :=
  x.1∈decs s ∧ valid x.1.2.1.1 x.2 ∧ energy x.2=N ∧ (index x.2+add s x.1)%p s=t%p s
def paint (s : Bool) (x : Path) := color x.2 + shade s x.1

def pathMatch (s : Bool) (N t : Int) : Match (path s N t) (paint s) := by
  apply combine _ _ (fun x => (x.1,index x.2))
  rintro ⟨z,i⟩
  by_cases g : z∈decs s ∧ (i+add s z)%p s=t%p s
  · have k := kinds ((memD s z.1 z.2.1 z.2.2).mp g.1)
    refine transport _ (Cell.slice z.2.1.1 i N) _ (fun y => color y + shade s z)
      Prod.snd (Prod.mk z) ?_ ?_ ?_
    · rintro ⟨y,x⟩ ⟨⟨_,u,w,_⟩,e⟩
      simp only [Prod.mk.injEq] at e
      exact ⟨⟨by rw [←e.1];exact u,e.2,w⟩,by simp [e.1],by simp [paint,e.1]⟩
    · rintro x ⟨u,v,w⟩
      exact ⟨⟨⟨g.1,u,w,by rw [v];exact g.2⟩,by simp [v]⟩,rfl⟩
    · exact congrMatch (P:=Cell.slice z.2.1.1 i N) (c:=color) (fun _ => Iff.rfl)
        (by intros;omega) (Cell.threeSignedIdentities _ _ _ k)
  · apply vacuous
    rintro ⟨y,x⟩ ⟨⟨u,_,_,w⟩,e⟩
    simp only [Prod.mk.injEq] at e
    exact g (by rw [←e.1,←e.2];exact ⟨u,w⟩)

theorem finiteCells (N : Int) :
    Small (fun x => (∃ k, (k=1 ∨ k=2 ∨ k=3) ∧ valid k x) ∧ energy x=N) := by
  let r := 100+20*N.natAbs
  refine ⟨Cell.allCells r,?_⟩
  rintro (⟨i,m,d,x⟩|⟨t,a,b,d⟩) ⟨⟨k,u,v⟩,e⟩
  · obtain ⟨_,w,z⟩ := v
    change (width x:Int)-x.length+k*m≤i ∧ i<(width x:Int)-x.length+k*(1-m) at z
    have h := cutSpec (xs:=x) w
    have j := widthSum x
    have l := triangleBounds m
    simp only [energy] at e
    have b : -(r:Int)≤i ∧ i≤r := by rcases u with rfl|rfl|rfl <;> omega
    exact List.mem_append.mpr (.inl (List.mem_flatMap.mpr
      ⟨i,boxSpec b.1 b.2,List.mem_flatMap.mpr ⟨m,boxSpec (by omega) (by omega),List.mem_flatMap.mpr
        ⟨d,everyBit _,List.mem_map.mpr ⟨x,shapesSpec w (by omega),rfl⟩⟩⟩⟩))
  · have g : (a.natAbs:Int)+b.natAbs≤N := by
      rw [←e];simp only [energy,Tiles.height]; split
      · exact (latticeBounds _ _).1
      · rename_i h;exact (latticeBounds _ _).2 (v.1.2.resolve_left h)
    exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨t,Network.everyTag _,List.mem_flatMap.mpr
      ⟨a,boxSpec (by omega) (by omega),List.mem_flatMap.mpr ⟨b,boxSpec (by omega) (by omega),
        List.mem_map.mpr ⟨d,everyBit _,rfl⟩⟩⟩⟩))

theorem pathSmall (s : Bool) (N t : Int) : Small (path s N t) := by
  have d : Small (fun x => x∈decs s) := ⟨_,fun _ v => v⟩
  apply (d.prod (finiteCells N)).sub
  rintro ⟨⟨a,l,e⟩,x⟩ ⟨w,v,g,_⟩
  exact ⟨w,⟨_,kinds ((memD _ _ _ _).mp w),v⟩,g⟩

def edgeI (k m r : Int) (e : Bool) := if e then r+k*(1-m)-1 else r+k*m
def outer : Path → Prop
| (z,.f i m _ x) => i=edgeI z.2.1.1 m (rank x) z.2.2
| (_,.h ..) => True

def toggle : Path → Path
| ((a,l,e),.f i m d x) => ((a,l,!e),.f (i+2*bit e-1) m d x)
| y => y

instance (s : Bool) (N t : Int) (x : Path) : Decidable (path s N t x) := by unfold path;infer_instance
instance (x : Path) : Decidable (outer x) := by
  rcases x with ⟨z,y⟩;cases y <;> simp only [outer] <;> infer_instance
def boundary (s : Bool) (N t : Int) :
    Match (fun x => path s N t x ∧ outer x) (paint s) := by
  apply removeMatched _ _ _ (fun _ v => v.1) (pathSmall _ _ _) (pathMatch _ _ _)
  refine ⟨toggle,?_⟩
  rintro ⟨⟨a,l,e⟩,y⟩
  cases y with
  | h => simp [outer]
  | f i m d x =>
    cases e <;> simp only [path,outer,edgeI,toggle,paint,memD,valid,index,energy,color,add,shade,
      bit,Intervals.reduced,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte] <;> grind
end OPAC.Port
