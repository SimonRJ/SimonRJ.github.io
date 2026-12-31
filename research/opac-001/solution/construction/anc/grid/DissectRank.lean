import DissectProject
import Outside

namespace OPAC.Dissect
open Port (Base G geo base smallBase geoSmall bit edgeI)
open Cell (valid color index)
open Tiles.Tag (q hi lo dp dm qp qm)
set_option maxHeartbeats 0
set_option maxRecDepth 50000
noncomputable section

abbrev Marked := Bool × Cell
def hue (z : Marked) := color z.2 + bit z.1
def powr (z : Marked) := index z.2 + bit z.1
def keep (k : Int) : Marked → Prop
| (e,.f i m _ x) => i=edgeI k m (rank x) e
| (_,.h ..) => True

def ok (k N : Int) (z : Marked) := valid k z.2 ∧ Cell.energy z.2=N
def endpoint (k N : Int) (z : Marked) := ok k N z ∧ keep k z

instance (k : Int) (z : Marked) : Decidable (keep k z) := by
  rcases z with ⟨e,x⟩; cases x <;> simp only [keep] <;> infer_instance

def turn : Marked → Marked
| (e,.f i m d x) => (!e,.f (i+2*bit e-1) m d x)
| y => y

def bounded (k N j : Int) (z : Marked) := ok k N z ∧ powr z=j
def rim (k N j : Int) (z : Marked) := bounded k N j z ∧ keep k z
instance (k N j : Int) (z : Marked) : Decidable (bounded k N j z) := by
  unfold bounded ok;infer_instance
instance (k N j : Int) (z : Marked) : Decidable (rim k N j z) := by
  unfold rim;infer_instance

def rimMatch (k N j : Int) (hk : k=1 ∨ k=2 ∨ k=3) :
    Match (rim k N j) hue := by
  apply removeMatched (bounded k N j) _ _ (fun _ h => h.1)
  · have t : Small (fun _ : Bool => True) := ⟨_,fun x _ => Network.everyBit x⟩
    exact (t.prod (Port.finiteCells N)).sub (fun _ w =>
      ⟨trivial,⟨k,hk,w.1.1⟩,w.1.2⟩)
  · apply combine _ _ Prod.fst
    intro e
    refine transport _ (Cell.slice k (j-bit e) N) _ (fun x => color x+bit e)
      Prod.snd (Prod.mk e) ?_ ?_ ?_
    · rintro ⟨l,x⟩ ⟨⟨⟨v,n⟩,i⟩,rfl⟩
      change index x+bit l=j at i
      exact ⟨⟨v,show index x=j-bit l by omega,n⟩,rfl,rfl⟩
    · rintro x ⟨v,i,n⟩
      exact ⟨⟨⟨⟨v,n⟩,by simp only [powr];omega⟩,rfl⟩,rfl⟩
    · exact congrMatch (P:=Cell.slice k (j-bit e) N) (c:=color)
        (fun _ => Iff.rfl) (by intros;omega) (Cell.threeSignedIdentities _ _ _ hk)
  · refine ⟨turn,?_⟩
    rintro ⟨e,x⟩
    cases x with
    | h => simp [rim,keep]
    | f => cases e <;>
       simp only [rim,bounded,ok,keep,edgeI,turn,hue,valid,index,Cell.energy,
        color,powr,bit,Intervals.reduced,Bool.not_true,Bool.not_false,
        Bool.false_eq_true,↓reduceIte] <;> grind

-- Partition and lattice endpoints after multiplication by 1-z.
def block (k : Int) (b : Base) (d : Bool) : List Marked :=
  [(false,.f (rank b.2+k*b.1) b.1 d b.2),
   (true,.f (rank b.2+k*(1-b.1)-1) b.1 d b.2)]
def parts (k : Int) (b : Base) :=
  if k=3 then block k b false ++ block k b true else block k b false

def pair (g : G) (t : Tiles.Tag) (d : Bool := false) : List Marked :=
  [(false,.h t g.2.1 g.2.2 d),(true,.h t g.2.1 g.2.2 d)]

def terms (k : Int) (g : G) : List Marked :=
  if g.1 then
    if k=1 then pair g q else if k=2 then pair g hi ++ pair g lo
    else pair g qp ++ pair g qm
  else if k=3 then pair g dp ++ pair g dm ++ pair g .c ++ pair g .c true
  else []

theorem pMem (k m i : Int) (hk : k=1 ∨ k=2 ∨ k=3)
    (d e : Bool) (x : Shape) (b : Base) :
    (e,Cell.f i m d x) ∈ parts k b ↔
       b=(m,x) ∧ Network.copies k d ∧ i=edgeI k m (rank x) e := by
  rcases b with ⟨l,y⟩
  cases e <;> cases d <;> simp [parts,block,Network.copies,edgeI] <;> grind

theorem hMem (k : Int) (hk : k=1 ∨ k=2 ∨ k=3)
    (a b : Int) (d e : Bool) (t : Tiles.Tag) (g : G) :
    (e,Cell.h t a b d) ∈ terms k g ↔
     g=(!Tiles.definite t,a,b) ∧ (d=false ∨ t=.c) ∧ Tiles.family t=k := by
  rcases g with ⟨f,u,v⟩
  cases t <;> cases f <;> cases e <;> simp [terms,pair,Tiles.definite,Tiles.family] <;> grind

def ends (k N : Int) :=
  (enum (smallBase N)).flatMap (parts k) ++ (enum (geoSmall N)).flatMap (terms k)

theorem endsMem (k N : Int) (hk : k=1 ∨ k=2 ∨ k=3) (y : Marked) :
    y ∈ ends k N ↔ endpoint k N y := by
  rcases y with ⟨e,⟨i,m,d,x⟩|⟨t,a,b,d⟩⟩
  · have no (g : G) : (e,Cell.f i m d x) ∉ terms k g := by
      unfold terms;(repeat' split) <;> simp [pair]
    simp only [ends,List.mem_append,List.mem_flatMap,enumMem,no,pMem k _ _ hk,endpoint,
      ok,keep,valid,Cell.energy,Intervals.reduced]
    cases e <;> rcases hk with rfl|rfl|rfl <;> simp [base,edgeI] <;> grind
  · have no (z : Base) : (e,Cell.h t a b d) ∉ parts k z := by
      unfold parts;split <;> simp [block]
    simp only [ends,List.mem_append,List.mem_flatMap,enumMem,no,hMem k hk,endpoint,
      ok,keep,valid,Cell.energy]
    cases h : Tiles.definite t <;>
      simp [geo,Cell.rawP,Tiles.height,Tiles.legal,h] <;> grind

theorem ndFlat {A B : Type} (f : A → List B) (l : List A) (nd : l.Nodup)
    (u : ∀ x, (f x).Nodup) (v : ∀ a b x, x ∈ f a → x ∈ f b → a=b) :
    (l.flatMap f).Nodup := by
  refine List.pairwise_flatMap.mpr ⟨fun x _ => u x,List.Pairwise.imp ?_ nd⟩
  intro a b ne x ha y hb eq
  subst y;exact ne (v _ _ _ ha hb)

theorem endsND (k N : Int) (hk : k=1 ∨ k=2 ∨ k=3) : (ends k N).Nodup := by
  have a : ∀ y ∈ (enum (smallBase N)).flatMap (parts k),
      ∃ e i m d x, y=(e,Cell.f i m d x) := by
    rintro y h
    obtain ⟨b,_,g⟩ := List.mem_flatMap.mp h
    rcases y with ⟨e,x⟩;cases x with
    | f i m d x => exact ⟨_,_,_,_,_,rfl⟩
    | h => unfold parts at g;split at g <;> simp [block] at g
  apply List.nodup_append.mpr
  refine ⟨ndFlat _ _ (Pick.noRepeat _) ?_ ?_,ndFlat _ _ (Pick.noRepeat _) ?_ ?_,?_⟩
  · intro b;unfold parts;split <;> simp [block]
  · rintro x y ⟨e,⟨i,m,d,v⟩|⟨t,a,b,d⟩⟩
    · simp only [pMem k _ _ hk];grind
    · unfold parts;split <;> simp [block]
  · intro g;unfold terms;(repeat' split) <;> simp [pair]
  · rintro x y ⟨e,⟨i,m,d,v⟩|⟨t,a,b,d⟩⟩
    · unfold terms;(repeat' split) <;> simp [pair]
    · simp only [hMem k hk];grind
  · rintro x hx y hy rfl
    obtain ⟨e,i,m,d,v,rfl⟩ := a x hx
    obtain ⟨g,_,p⟩ := List.mem_flatMap.mp hy
    unfold terms at p;(repeat' split at p) <;> simp [pair] at p

def total {X : Type} (l : List X) (w : X → Int) := (l.map w).sum
theorem totalFlat {X Y : Type} (l : List X) (f : X → List Y) (w : Y → Int) :
    total (l.flatMap f) w = total l (fun x => total (f x) w) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [total,List.flatMap_cons,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons] at *;rw [ih]

theorem totalSub {X : Type} (l : List X) (f g : X → Int) :
    total l f - total l g = total l (fun x => f x - g x) := by
  induction l with
  | nil => simp [total]
  | cons x l ih => simp only [total,List.map_cons,List.sum_cons] at *;omega

def term (w : Int → Int) (z : Marked) := sigma (hue z) * w (powr z)

theorem signed (k N : Int) (hk : k=1 ∨ k=2 ∨ k=3) (w : Int → Int) :
    total (ends k N) (term w) = 0 := by
  let f (x : Marked) := (rimMatch k N (powr x) hk).run x
  have h (x : Marked) (hx : x ∈ ends k N) :
      f x ∈ ends k N ∧ f (f x)=x ∧ term w (f x) = -term w x := by
    obtain ⟨a,b⟩ := (endsMem k N hk x).mp hx
    obtain ⟨⟨⟨v,j⟩,t⟩,d,l⟩ := (rimMatch k N (powr x) hk).spec x ⟨⟨a,rfl⟩,b⟩
    change powr (f x)=powr x at j
    refine ⟨(endsMem k N hk _).mpr ⟨v,t⟩,?_,?_⟩
    · change (rimMatch k N (powr (f x)) hk).run (f x)=x
      rw [j];exact d
    · change hue (f x)%2≠hue x%2 at l
      have sw : sigma (hue (f x)) = -sigma (hue x) := by unfold sigma;split <;> split <;> omega
      unfold term;rw [j,sw,Int.neg_mul]
  have p := permute (endsND k N hk) f (fun x hx => ⟨(h x hx).1,(h x hx).2.1⟩)
  have e := totalPerm p (term w)
  rw [List.map_map, List.map_congr_left (f:=term w ∘ f) (g:=fun x => -term w x)
    (fun x hx => (h x hx).2.2)] at e
  have neg (l : List Marked) :
      (l.map (fun x => -term w x)).sum = -(l.map (term w)).sum := by
    induction l with
    | nil => simp
    | cons a as ih => simp only [List.map_cons,List.sum_cons,ih];omega
  rw [neg] at e
  unfold total;omega

def rowTest (p g r k i j : Int) :=
   (if k=3 then 1 else 2) * d p (k*r) (i+g*k-j)

def theta (p g r k i : Int) (b : Base) :=
 let w := rowTest p g r k i
 total (parts k b) (term w)
def hsum (p g r k i : Int) (l : G) :=
 -(total (terms k l) (term (rowTest p g r k i)))

theorem rankEq (p g r k i N : Int) (hk : k=1 ∨ k=2 ∨ k=3) :
    total (enum (smallBase N)) (theta p g r k i) =
    total (enum (geoSmall N)) (hsum p g r k i) := by
  have h := signed k N hk (rowTest p g r k i)
  unfold ends total at h
  rw [List.map_append,List.sum_append] at h
  change total _ _ + total _ _ = 0 at h
  rw [totalFlat,totalFlat] at h
  unfold theta hsum
  dsimp only
  have neg {X : Type} (l : List X) (w : X → Int) :
      total l (fun x => -w x) = -total l w := by
    induction l with
    | nil => simp [total]
    | cons x l ih => simp only [total,List.map_cons,List.sum_cons] at *;omega
  rw [neg]
  omega
