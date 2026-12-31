import MixedProduct

/-!
Match the reindexed versions of the four Garvan formulas. For the
first common-base formula the factor 1/2 is cleared by taking two
copies of the product; the second lattice copy is transposed. The
first mixed-base formula needs no reindexing. In the second one the
second upper summation limit is 2n-2.
-/
namespace OPAC.Mixed.Series.Reindex
open Tiles.Tag (q hi lo)
set_option maxHeartbeats 1500000

def index (a b : Int) := if 0≤b then a+2*b else -a-2*b-1
def recover (u j : Int) := if 0≤j then u-2*j else -u-2*j-1

theorem coneTo (a b : Int) (h : Tiles.cone a b) :
    2*b ≤ index a b ∧ -2*b ≤ index a b ∧ recover (index a b) b=a := by
  unfold Tiles.cone at h
  unfold recover index
  split <;> omega

theorem coneFrom (u j : Int) (l : 2*j ≤ u) (r : -2*j ≤ u) :
    Tiles.cone (recover u j) j ∧ index (recover u j) j=u ∧
    Lattice.Q (recover u j) j=Lattice.E u j ∧
    (recover u j+j+(if recover u j<0 then 0 else 1))%2=(u+j+1)%2 := by
  unfold Tiles.cone index recover Lattice.Q Lattice.E
  split <;> grind

def degree (k u j : Int) (s : Bool) :=
  if k=1 then
    let v := if 0≤j then u-3*j else -u-3*j-1
    if s then -v else v
  else if s then u+1 else -u

inductive Common where
| p (x u a b : Shape) (j : Int) (c : Bool)
| h (u j : Int) (s : Bool)
deriving DecidableEq

def commonAt (k i N : Int) : Common → Prop
| .p x u a b j c => (c=false ∨ k=1) ∧
    productSlice ⟨k,true⟩ i (2*N) (.p x u a b j false)
| .h u j s => 2*j ≤ u ∧ -2*j ≤ u ∧ degree k u j s=i ∧ Lattice.E u j=2*N
def commonSign : Common → Int
| .p _ u a b _ _ => (u.length:Int)+a.length+b.length
| .h u j _ => u+j+1

def port (k i N : Int) (x : Bool × ProductTerm) :=
  (x.1=false ∨ k=1) ∧ productSlice ⟨k,true⟩ i (2*N) x.2
def portSign (k i : Int) (x : Bool × ProductTerm) := productSign ⟨k,true⟩ i x.2

def ports {k : Int} (v : Mixed.OK k) (i N : Int) : Match (port k i N) (portSign k i) := by
  have vk : k=1 ∨ k=2 ∨ k=3 := by unfold Mixed.OK at v;omega
  obtain ⟨f,h⟩ := commonProduct k i N vk
  refine ⟨fun x => (x.1,f x.2),?_⟩
  rintro ⟨c,x⟩ ⟨p,g⟩
  obtain ⟨b,r,w⟩ := h x g
  exact ⟨⟨p,b⟩,by simp [r],w⟩

def send (k : Int) : Common → Bool × ProductTerm
| .p x u a b j c => (c,.p x u a b j false)
| .h u j s =>
  let a := recover u j
  if k=1 then
    if s then (true,.h (.com q j a false)) else (false,.h (.com q a j false))
  else (false,.h (.com (if s=decide (0≤j) then hi else lo) a j false))

def back (k : Int) : Bool × ProductTerm → Common
| (c,.p x u a b j _) => .p x u a b j c
| (c,.h (.com t a b _)) =>
  if k=1 then
    if c then .h (index b a) a true else .h (index a b) b false
  else .h (index a b) b (decide (t=hi) == decide (0≤b))
| (_,.h (.mix ..)) => .h 0 0 false

theorem commonGo {k : Int} (v : Mixed.OK k) (i N : Int) (x : Common)
    (g : commonAt k i N x) : port k i N (send k x) ∧ back k (send k x)=x ∧
    portSign k i (send k x)%2=commonSign x%2 := by
  cases x with
  | p => exact ⟨g,rfl,rfl⟩
  | h u j s =>
    obtain ⟨l,r,y,w⟩ := g
    obtain ⟨p,e,t,z⟩ := coneFrom u j l r
    have rev : Tiles.cone j (recover u j) := by unfold Tiles.cone at *;grind
    have tr : Lattice.Q j (recover u j)=2*N := by
      rw [←w,←t];unfold Lattice.Q;grind
    have neg : j<0 ↔ recover u j<0 := by unfold Tiles.cone at *;grind
    have deg : recover u j-j = if 0≤j then u-3*j else -u-3*j-1 := by
      unfold recover;split <;> omega
    have dg : recover u j+2*j = if 0≤j then u else -u-1 := by
      unfold recover;split <;> omega
    rcases v with rfl|rfl <;> cases s <;>
      simp [port,send,back,portSign,commonSign,productSlice,productSign,slice,rhs,color,rhsSign,
            Cell.slice,Cell.valid,Cell.energy,Cell.index,Cell.color,Tiles.degree,Tiles.height,
            Tiles.legal,Tiles.family,Tiles.parity,Tiles.definite,degree,e,p,rev,tr,t,w,neg] at y ⊢ <;>
      grind

theorem commonBack {k : Int} (v : Mixed.OK k) (i N : Int) (x : Bool × ProductTerm)
    (g : port k i N x) : commonAt k i N (back k x) ∧ send k (back k x)=x := by
  rcases x with ⟨c,⟨x,u,a,b,j,s⟩|⟨⟨m,t⟩|⟨t,a,b,d⟩⟩⟩
  · have h : s=false := by
      have z : s=false ∨ k=3 := g.2.1
      unfold Mixed.OK at v;grind
    subst s;exact ⟨g,rfl⟩
  · simp [port,productSlice,slice,rhs] at g
  · have h : Tiles.cone a b ∧ d=false ∧
        ((k=1 ∧ t=q) ∨ (k=2 ∧ c=false ∧ (t=hi ∨ t=lo))) := by
      cases t <;> simp [port,productSlice,slice,rhs,Cell.slice,Cell.valid,Tiles.legal,
        Tiles.definite,Tiles.family,Mixed.OK] at g v <;> grind
    obtain ⟨p,rfl,y⟩ := h
    have rev : Tiles.cone b a := by unfold Tiles.cone at *;grind
    obtain ⟨l,r,w⟩ := coneTo a b p
    obtain ⟨l',r',w'⟩ := coneTo b a rev
    have u := (coneFrom _ _ l r).2.2.1
    have u' := (coneFrom _ _ l' r').2.2.1
    rw [w] at u
    rw [w',show Lattice.Q b a=Lattice.Q a b by unfold Lattice.Q;grind] at u'
    rcases y with ⟨rfl,rfl⟩|⟨rfl,rfl,rfl|rfl⟩
    · cases c <;>
        simp [commonAt,port,productSlice,slice,rhs,Cell.slice,Cell.energy,Cell.index,Tiles.height,
              Tiles.degree,Tiles.definite,send,back,degree,w,w',l,l',r,r'] at g ⊢ <;>
        unfold index at * <;> grind
    all_goals
      simp [commonAt,port,productSlice,slice,rhs,Cell.slice,Cell.energy,Cell.index,Tiles.height,
            Tiles.degree,Tiles.definite,send,back,degree,w,l,r] at g ⊢ <;>
        unfold index at * <;> grind

def common {k : Int} (ok : Mixed.OK k) (i N : Int) : Match (commonAt k i N) commonSign :=
  transport _ _ _ _ (send k) (back k) (commonGo ok i N) (commonBack ok i N) (ports ok i N)

#print axioms common

-- U_j contains the pair of powers -m and m+1 for 0 ≤ m ≤ j.
-- The bit t selects the second sum, whose outer index starts at one.
inductive Corrected where
| p (x u a b : Shape) (j : Int)
| h (n m : Int) (s t : Bool)
deriving DecidableEq

def correctedAt (i N : Int) : Corrected → Prop
| .p x u a b j => productSlice ⟨2,false⟩ i (2*N) (.p x u a b j false)
| .h n m s t =>
  (if t then 1≤n else 0≤n) ∧ 0≤m ∧ m≤(if t then 2*n-2 else 2*n) ∧
  (if s then m+1 else -m)=i ∧
  (if t then 6*n*n-4*n else 6*n*n+4*n)-m*(m+1)=2*N

def correctedSign : Corrected → Int
| .p _ u a b _ => (u.length:Int)+a.length+b.length
| .h n _ _ t => n+1+(if t then 1 else 0)

def contract : Corrected → ProductTerm
| .p x u a b j => .p x u a b j false
| .h n _ _ t => .h (.mix (if t then n-1 else n) t)

def expand (i : Int) : ProductTerm → Corrected
| .p x u a b j _ => .p x u a b j
| .h (.mix b t) => .h (if t then b+1 else b) (if i≤0 then -i else i-1) (decide (0<i)) t
| .h (.com ..) => .h 0 0 false false

theorem correctedGo (i N : Int) (x : Corrected) (g : correctedAt i N x) :
    productSlice ⟨2,false⟩ i (2*N) (contract x) ∧ expand i (contract x)=x ∧
    productSign ⟨2,false⟩ i (contract x)%2=correctedSign x%2 := by
  cases x with
  | p => exact ⟨g,rfl,rfl⟩
  | h n m s t =>
    cases s <;> cases t <;>
      simp [correctedAt,contract,expand,productSlice,slice,rhs,Mixed.slice,left,right,height,
            Lattice.T,productSign,color,rhsSign,Mixed.color,parity,correctedSign] at g ⊢ <;> grind

theorem correctedBack (i N : Int) (x : ProductTerm)
    (g : productSlice ⟨2,false⟩ i (2*N) x) :
    correctedAt i N (expand i x) ∧ contract (expand i x)=x := by
  rcases x with ⟨x,u,a,b,j,c⟩ | ⟨⟨b,t⟩|⟨v,a,b,c⟩⟩
  · have e : c=false ∨ (2:Int)=3 := g.1
    have := e.resolve_right (by decide)
    subst c
    exact ⟨g,rfl⟩
  · cases t <;> simp [correctedAt,expand,contract,productSlice,slice,rhs,Mixed.slice,left,right,
      height,Lattice.T] at g ⊢ <;> grind
  · simp [productSlice,slice,rhs] at g

def corrected (i N : Int) : Match (correctedAt i N) correctedSign :=
  transport _ _ _ _ contract (expand i) (correctedGo i N) (correctedBack i N) (productTwo i N)

#print axioms corrected
end OPAC.Mixed.Series.Reindex
