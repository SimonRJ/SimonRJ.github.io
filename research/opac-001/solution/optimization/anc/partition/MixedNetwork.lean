import MixedTiles
namespace OPAC.Mixed
open Lattice (T)

inductive Node where
 | low (m : Int) (x : Shape)
 | high (m : Int) (x : Shape)
 | mid (m : Int) (x : Shape)
 | lat (s t : Bool) (b : Int)
deriving DecidableEq
open Node

def valid (k i : Int) : Node → Prop
| low m x => IsPart x ∧ rank x ≤ i-k*m
| high m x => IsPart x ∧ rank x ≤ i-k*m-3
| mid _ x => IsPart x
| lat s _ b => 0 ≤ b ∧ left k b ≤ power s i ∧ power s i ≤ right k b

def price (k i : Int) : Node → Int
| low m x => k*T m + 2*d k*x.sum
| high m x | mid m x => k*T m + 2*d k*((x.sum:Int) - (i-k*m) + 1)
| lat s t b => cost k i s t b

def sign (k i : Int) : Node → Int
| low m _ | high m _ => m
| mid m _ => m+1
| lat s t b => shade k i s t b

def put : Tile → Node
| .zero m => low m []
| .two m => mid m []
| .face s t b => lat s t b

def hit (k i : Int) : Node → Option Tile
| low m x => if i-k*m=0 ∧ x=[] then some (.zero m) else none
| mid m x => if i-k*m=2 ∧ x=[] then some (.two m) else none
| high .. => none
| lat s t b => if edge k s b=i then some (.face s t b) else none

def normal (k i : Int) : Node → Node
| low m x => mid m (dy (i-k*m) x)
| high m x => mid m x
| mid m x => if rank x ≤ i-k*m-3 then high m x else low m (undy (i-k*m) x)
| lat s t b => lat (!s) t b

def main (k i : Int) (x : Node) :=
  match hit k i x with
  | some y => put (Tile.flip k y)
  | none => normal k i x

theorem embed {k i : Int} (ok : OK k) {y : Tile} (v : y.valid) (e : y.idx k=i) :
    valid k i (put y) ∧ hit k i (put y)=some y ∧ price k i (put y)=y.price k ∧
      sign k i (put y)=y.sign k := by
  subst i
  cases y with
  | face s t b =>
    have := width ok (b:=b) v
    cases s <;> simp [put,valid,hit,price,sign,Tile.sign,Tile.price,Tile.idx,
                       edge,power,Tile.valid] at * <;> omega
  | zero m =>
    simp [put,valid,hit,price,sign,Tile.sign,Tile.price,Tile.idx,IsPart,Valid,rank]
  | two m =>
    simp [put,valid,hit,price,sign,Tile.sign,Tile.price,Tile.idx,IsPart,Valid] <;> grind

theorem expose {k i : Int} {x : Node} {y : Tile} (v : valid k i x) (h : hit k i x=some y) :
    y.valid ∧ y.idx k=i ∧ put y=x := by
  cases x <;> simp [hit] at h <;> simp [valid] at v
  all_goals
    simp [Tile.valid,Tile.idx,put] at * <;> grind [Tile.valid,Tile.idx,put]

def Result (k i : Int) (x : Node) := valid k i (main k i x) ∧ main k i (main k i x)=x ∧
    price k i (main k i x)=price k i x ∧ sign k i (main k i x)%2 ≠ sign k i x%2

theorem boundary {k i : Int} (ok : OK k) {x : Node} {y : Tile} (v : valid k i x)
    (h : hit k i x=some y) : Result k i x := by
  obtain ⟨a,b,rfl⟩ := expose v h
  obtain ⟨_,_,p,q⟩ := embed ok a b
  obtain ⟨f,g,t,w,s⟩ := Tile.allGood ok y a
  obtain ⟨v',h',p',q'⟩ := embed ok f (t.trans b)
  have e : main k i (put y) = put (Tile.flip k y) := by simp [main,h]
  rw [Result,e,p',q',p,q]
  exact ⟨v',by simp [main,h',g],w,s⟩

theorem mainOf {k i : Int} {x : Node} (h : hit k i x=none) : main k i x=normal k i x := by
  simp [main,h]

theorem symmetric {k i : Int} (x : Node) (v : valid k i x) (g : Result k i x) :
    Result k i (main k i x) := by
  obtain ⟨_,t,e,s⟩ := g
  rw [Result,t];exact ⟨v,rfl,e.symm,Ne.symm s⟩

theorem lowPair (k i m : Int) (x : Shape) (v : valid k i (low m x))
    (h : hit k i (low m x)=none) : Result k i (low m x) := by
  obtain ⟨g,r⟩ := v
  have e : x≠[] ∨ i-k*m≠0 := by simp [hit] at h;grind
  obtain ⟨a,b,c,u,y⟩ := dySpec _ _ g r e
  have hh : hit k i (mid m (dy (i-k*m) x))=none := by simp [hit];grind
  rw [Result,mainOf h,normal,mainOf hh,normal,ite_eq_right (by omega),u]
  exact ⟨a,rfl,by simp only [price,c];grind,by simp only [sign];omega⟩

theorem highPair (k i m : Int) (x : Shape) (v : valid k i (high m x)) :
    Result k i (high m x) := by
  obtain ⟨g,r⟩ := v
  have h : hit k i (mid m x)=none := by
    simp [hit];intro e t;subst x;simp [rank] at r;omega
  rw [Result, mainOf (show hit k i (high m x)=none from rfl),normal,mainOf h,
    normal,ite_eq_left r]
  exact ⟨g,rfl,rfl,by simp only [sign];omega⟩

theorem interior {k : Int} (ok : OK k) (i : Int) (s t : Bool) (b : Int)
    (v : valid k i (lat s t b)) (h : hit k i (lat s t b)=none) :
    Result k i (lat s t b) := by
  have w : valid k i (lat (!s) t b) ∧ hit k i (lat (!s) t b)=none := by
    cases s <;> simp [valid,hit,edge,power] at * <;> omega
  rw [Result,mainOf h,normal,mainOf w.2,normal,Bool.not_not]
  exact ⟨w.1,rfl,translate ok i s t b⟩

theorem primary {k : Int} (ok : OK k) (i : Int) (x : Node) (v : valid k i x) :
    Result k i x := by
  cases h : hit k i x with
  | some y => exact boundary ok v h
  | none =>
    cases x with
    | low => exact lowPair _ _ _ _ v h
    | high => exact highPair _ _ _ _ v
    | lat => exact interior ok _ _ _ _ v h
    | mid m x =>
      by_cases e : rank x ≤ i-k*m-3
      · exact symmetric _ (show valid k i (high m x) from ⟨v,e⟩)
          (highPair _ _ _ _ ⟨v,e⟩)
      · have exc : x≠[] ∨ i-k*m≠2 := by simp [hit] at h;grind
        obtain ⟨u,l,r,y⟩ := undySpec (i-k*m) x v (by omega) exc
        have hy : hit k i (low m (undy (i-k*m) x))=none := by simp [hit];grind
        have z : valid k i (low m (undy (i-k*m) x)) := ⟨u,l⟩
        have t := symmetric _ z (lowPair _ _ _ _ z hy)
        rw [mainOf hy,normal,r] at t
        exact t

def mirror (k i : Int) : Node → Node
| low m x => if rank x ≤ i-k*(1-m) then low (1-m) x else low m x
| high m x => if rank x ≤ i-k*(1-m-2*d k)-3 then high (1-m-2*d k) x else high m x
| mid m x => mid (1-m-2*d k) x
| lat s t b => lat s t b

theorem raw (k i m x : Int) :
    k*T m + 2*d k*(x - (i-k*m) + 1) + step k i = k*T (m+d k) + 2*d k*x := by
  unfold step T;grind

theorem shiftEq (k i m x : Int) :
    k*T (1-m-2*d k) + 2*d k*(x - (i-k*(1-m-2*d k)) + 1) =
    k*T m + 2*d k*(x - (i-k*m) + 1) := by
  have u := raw k i (1-m-2*d k) x
  rw [show 1-m-2*d k+d k=1-(m+d k) by omega,Lattice.mirror] at u
  have := raw k i m x
  omega

theorem secondary (k i : Int) (x : Node) (v : valid k i x) :
    valid k i (mirror k i x) ∧ mirror k i (mirror k i x)=x ∧
    price k i (mirror k i x)=price k i x ∧
    (mirror k i x ≠ x → sign k i (mirror k i x)%2≠sign k i x%2) := by
  cases x with
  | low m x =>
    have := Lattice.mirror m
    simp only [valid] at v
    rw [mirror];split <;> simp only [valid,mirror,price,sign] <;> grind
  | high m x =>
    have := shiftEq k i m x.sum
    simp only [valid] at v
    rw [mirror];split <;> simp only [valid,mirror,price,sign] <;> grind
  | mid m x =>
    have := shiftEq k i m x.sum
    simp only [valid,mirror,price,sign] at *;grind
  | lat => exact ⟨v,rfl,rfl,fun h => False.elim (h rfl)⟩
#print axioms primary
#print axioms secondary
end OPAC.Mixed
