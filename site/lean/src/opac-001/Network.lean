import Tiles
import Dyson
namespace OPAC.Network
open Tiles (Tag Tile)
open Lattice (T)
set_option maxHeartbeats 1500000
inductive Node where
 | low (m : Int) (d : Bool) (x : Shape)
 | high (m : Int) (d : Bool) (x : Shape)
 | mid (m : Int) (d : Bool) (x : Shape)
 | lat (s : Bool) (t : Tag) (a b : Int) (d : Bool)
deriving DecidableEq
open Node

def copies (k : Int) (d : Bool) := (k=1 ∨ k=2 ∨ k=3) ∧ (d=false ∨ k=3)
def valid (k i : Int) : Node → Prop
| low m d x => copies k d ∧ IsPart x ∧ rank x ≤ i-k*m
| high m d x => copies k d ∧ IsPart x ∧ rank x ≤ i-k*m-3
| mid _ d x => copies k d ∧ IsPart x
| lat s t a b d =>
  Tiles.legal t a b d ∧ Tiles.family t=k ∧ Tiles.idx (.face s t a b d)=i

def price (k i : Int) : Node → Int
| low m _ x => T m + 2*x.sum
| high m _ x | mid m _ x => T m + 2*((x.sum:Int) - (i-k*m) + 1)
| lat s t a b d => Tiles.energy (.face s t a b d)

def sign : Node → Int
| low m _ _ | high m _ _ => m
| mid m _ _ => m+1
| lat s t a b d => Tiles.color (.face s t a b d)

def put : Tile → Node
| .zero _ m d => low m d []
| .two _ m d => mid m d []
| .face s t a b d => lat s t a b d

def hit (k i : Int) : Node → Option Tile
| low m d x => if i-k*m=0 ∧ x=[] then some (.zero k m d) else none
| mid m d x => if i-k*m=2 ∧ x=[] then some (.two k m d) else none
| high .. => none
| lat s t a b d => some (.face s t a b d)

def normal (k i : Int) : Node → Node
| low m d x => mid m d (dy (i-k*m) x)
| high m d x => mid m d x
| mid m d x => if rank x ≤ i-k*m-3 then high m d x else low m d (undy (i-k*m) x)
| lat s t a b d => lat s t a b d

def main (k i : Int) (x : Node) :=
  match hit k i x with
  | some y => put (Tiles.flip y)
  | none => normal k i x

theorem embed {k i : Int} {y : Tile} (v : Tiles.valid y) (g : Tiles.kind y=k) (e : Tiles.idx y=i) :
    valid k i (put y) ∧ hit k i (put y)=some y ∧ price k i (put y)=Tiles.energy y ∧
      sign (put y)=Tiles.color y := by
  subst k;subst i
  cases y with
  | face => exact ⟨⟨v,rfl,rfl⟩,rfl,rfl,rfl⟩
  | zero m d b =>
    simp [put,valid,hit,price,sign,Tiles.color,Tiles.energy,Tiles.kind,Tiles.idx,
      IsPart,Valid,rank]
    exact v
  | two m d b =>
    simp [put,valid,hit,price,sign,Tiles.color,Tiles.energy,Tiles.kind,Tiles.idx,
      IsPart,Valid,copies,Tiles.valid] at *
    grind

theorem expose {k i : Int} {x : Node} {y : Tile} (v : valid k i x) (h : hit k i x=some y) :
    Tiles.valid y ∧ Tiles.kind y=k ∧ Tiles.idx y=i ∧ put y=x := by
  cases x <;> simp [hit] at h <;> simp [valid] at v
  all_goals
    obtain ⟨_,_,rfl⟩ := h <;> simp [Tiles.kind,Tiles.valid,Tiles.idx,put,copies] at * <;> grind

def Result (k i : Int) (x : Node) := valid k i (main k i x) ∧ main k i (main k i x)=x ∧
    price k i (main k i x)=price k i x ∧ sign (main k i x)%2 ≠ sign x%2

theorem boundary {k i : Int} {x : Node} {y : Tile} (v : valid k i x) (h : hit k i x=some y) :
    Result k i x := by
  obtain ⟨a,b,c,rfl⟩ := expose v h
  obtain ⟨_,_,p,q⟩ := embed a b c
  obtain ⟨f,g,u,t,w,s⟩ := Tiles.allTiles y a
  obtain ⟨v',h',p',q'⟩ := embed f (u.trans b) (t.trans c)
  have e : main k i (put y) = put (Tiles.flip y) := by simp [main,h]
  rw [Result,e,p',q',p,q]
  exact ⟨v',by simp [main,h',g],w,s⟩

theorem mainOf {k i : Int} {x : Node} (h : hit k i x=none) : main k i x=normal k i x := by
  simp [main,h]

theorem symmetric {k i : Int} (x : Node) (v : valid k i x) (g : Result k i x) :
    Result k i (main k i x) := by
  obtain ⟨_,t,e,s⟩ := g
  rw [Result,t];exact ⟨v,rfl,e.symm,Ne.symm s⟩

theorem lowPair (k i m : Int) (d : Bool) (x : Shape) (v : valid k i (low m d x))
    (h : hit k i (low m d x)=none) : Result k i (low m d x) := by
  obtain ⟨cp,g,r⟩ := v
  have e : x≠[] ∨ i-k*m≠0 := by simp [hit] at h;grind
  obtain ⟨a,b,c,u,y⟩ := dySpec _ _ g r e
  have hh : hit k i (mid m d (dy (i-k*m) x))=none := by simp [hit];grind
  rw [Result,mainOf h,normal,mainOf hh,normal,ite_eq_right (by omega),u]
  exact ⟨⟨cp,a⟩,rfl,by simp only [price];omega,by simp only [sign];omega⟩

theorem highPair (k i m : Int) (d : Bool) (x : Shape) (v : valid k i (high m d x)) :
    Result k i (high m d x) := by
  obtain ⟨cp,g,r⟩ := v
  have h : hit k i (mid m d x)=none := by
    simp [hit];intro e t;subst x;simp [rank] at r;omega
  rw [Result, mainOf (show hit k i (high m d x)=none from rfl),normal,mainOf h,
    normal,ite_eq_left r]
  exact ⟨⟨cp,g⟩,rfl,rfl,by simp only [sign];omega⟩

theorem primary (k i : Int) (x : Node) (v : valid k i x) : Result k i x := by
  cases h : hit k i x with
  | some y => exact boundary v h
  | none =>
    cases x with
    | low => exact lowPair _ _ _ _ _ v h
    | high => exact highPair _ _ _ _ _ v
    | lat => contradiction
    | mid m d x =>
      obtain ⟨cp,g⟩ := v
      by_cases e : rank x ≤ i-k*m-3
      · have t := symmetric _ (show valid k i (high m d x) from ⟨cp,g,e⟩)
          (highPair _ _ _ _ _ ⟨cp,g,e⟩)
        exact t
      · have exc : x≠[] ∨ i-k*m≠2 := by simp [hit] at h;grind
        obtain ⟨u,l,r,y⟩ := undySpec (i-k*m) x g (by omega) exc
        have hy : hit k i (low m d (undy (i-k*m) x))=none := by simp [hit];grind
        have z : valid k i (low m d (undy (i-k*m) x)) := ⟨cp,u,l⟩
        have t := symmetric _ z (lowPair _ _ _ _ _ z hy)
        rw [mainOf hy,normal,r] at t
        exact t

def mirror (k i : Int) : Node → Node
| low m d x => if rank x ≤ i-k*(1-m) then low (1-m) d x else low m d x
| high m d x => if rank x ≤ i-k*(1-m-2*k)-3 then high (1-m-2*k) d x else high m d x
| mid m d x => mid (1-m-2*k) d x
| lat s t a b d => lat s t a b d

theorem shiftEq (k i m : Int) :
    T (1-m-2*k) - 2*(i-k*(1-m-2*k)) = T m - 2*(i-k*m) := by
  unfold T;grind

theorem secondary (k i : Int) (x : Node) (v : valid k i x) :
    valid k i (mirror k i x) ∧ mirror k i (mirror k i x)=x ∧
    price k i (mirror k i x)=price k i x ∧
    (mirror k i x ≠ x → sign (mirror k i x)%2≠sign x%2) := by
  cases x with
  | low m d x =>
    have := Lattice.mirror m
    simp only [valid] at v
    rw [mirror];split
    · simp only [valid,mirror,price,sign];grind
    · simp only [valid,mirror,price,sign];grind
  | high m d x =>
    have := shiftEq k i m
    simp only [valid] at v
    rw [mirror];split
    · simp only [valid,mirror,price,sign];grind
    · simp only [valid,mirror,price,sign];grind
  | mid m d x =>
    have := shiftEq k i m
    simp only [valid] at v
    simp only [valid,mirror,price,sign];grind
  | lat => exact ⟨v,rfl,rfl,fun h => False.elim (h rfl)⟩
#print axioms primary
#print axioms secondary
end OPAC.Network
