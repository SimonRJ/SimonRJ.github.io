import Functional
import Intervals
namespace OPAC
variable {X Y : Type}

def transport (p : X → Prop) (q : Y → Prop) (a : X → Int) (b : Y → Int)
    (u : X → Y) (v : Y → X) (go : ∀ x, p x → q (u x) ∧ v (u x)=x ∧ b (u x)%2=a x%2)
    (back : ∀ y, q y → p (v y) ∧ u (v y)=y) (m : Match q b) : Match p a := by
  obtain ⟨f,h⟩ := m
  refine ⟨fun x => v (f (u x)),?_⟩
  intro x hx
  obtain ⟨g,t,c⟩ := go x hx
  obtain ⟨j,r,w⟩ := h _ g
  obtain ⟨l,d⟩ := back _ j
  obtain ⟨_,_,z⟩ := go _ l
  rw [d] at z
  exact ⟨l,by rw [d,r,t],by rw [←z,←c];exact w⟩

inductive Cell where
| f (i m : Int) (d : Bool) (x : Shape)
| h (t : Tiles.Tag) (a b : Int) (d : Bool)
deriving DecidableEq
namespace Cell
open Network (copies Node)
open Lattice (T shift)
def index : Cell → Int
| f i _ _ _ => i
| h t a b _ => Tiles.degree t a b
def energy : Cell → Int
| f _ m _ x => T m + 2*x.sum
| h t a b _ => Tiles.height t a b
def color : Cell → Int
| f _ m _ _ => m
| h t a b _ => Tiles.parity t a b

def valid (k : Int) : Cell → Prop
| f i m d x => copies k d ∧ IsPart x ∧ Intervals.reduced k m (rank x) i
| h t a b d => Tiles.legal t a b d ∧ Tiles.family t=k

def slice (k i n : Int) (x : Cell) := valid k x ∧ index x=i ∧ energy x=n
def nxt (k i : Int) := i+(k*k-3)
def obs (k i n : Int) (y : Bool × Cell) :=
  if y.1 then slice k (nxt k i) (n+shift k i) y.2 else slice k i n y.2
def signed (k : Int) (y : Bool × Cell) := color y.2 + if y.1 then k else 0

def send (k : Int) : Bool × Cell → Node
| (false,f _ m d x) => .low m d x
| (true,f _ m d x) => .high (m-k) d x
| (s,h t a b d) => .lat s t a b d

def ret (k i : Int) : Node → Bool × Cell
| .low m d x => (false,f i m d x)
| .high m d x => (true,f (nxt k i) (m+k) d x)
| .mid m d x => (false,f i m d x)
| .lat s t a b d => (s,h t a b d)

def ext (k i n : Int) (x : Node) := Network.fiber k i n x ∧ Network.mirror k i x=x

theorem eLow (k i n m : Int) (d : Bool) (x : Shape) :
    ext k i n (.low m d x) ↔ slice k i n (f i m d x) := by
  simp only [ext,Network.fiber,Network.valid,Network.mirror,Network.price,slice,
    valid,index,energy,Intervals.reduced]
  split <;> grind

theorem eHigh (k i n m : Int) (d : Bool) (x : Shape) :
    ext k i n (.high m d x) ↔ slice k (nxt k i) (n+shift k i) (f (nxt k i) (m+k) d x) := by
  have eq := Lattice.raw k i m
  have alt : nxt k i-k*(1-(m+k))= i-k*(1-m-2*k)-3 := by unfold nxt;grind
  simp only [ext,Network.fiber,Network.valid,Network.mirror,Network.price,slice,
    valid,index,energy,Intervals.reduced,nxt] at *
  split <;> grind

theorem eLat (k i n : Int) (s : Bool) (t : Tiles.Tag) (a b : Int) (d : Bool) :
    ext k i n (.lat s t a b d) ↔ obs k i n (s,h t a b d) := by
  cases s <;> simp [ext,Network.fiber,Network.valid,Network.mirror,Network.price,
    Tiles.idx,Tiles.energy,obs,slice,valid,index,energy,nxt] <;> grind

theorem encode (k i n : Int) (z : Bool × Cell) (g : obs k i n z) :
    ext k i n (send k z) ∧ ret k i (send k z)=z ∧ Network.sign (send k z)%2=signed k z%2 := by
  rcases z with ⟨s,⟨j,m,d,x⟩|⟨t,a,b,d⟩⟩
  · cases s
    · have e : j=i := g.2.1
      subst j
      exact ⟨(eLow ..).mpr g,rfl,by simp [send,signed,Network.sign,color]⟩
    · have e : j=nxt k i := g.2.1
      subst j
      simp only [send,eHigh,ret,Int.sub_add_cancel,Network.sign,signed,color,ite_true]
      exact ⟨g,True.intro,by omega⟩
  · have bnd := (eLat ..).mpr g
    rw [send,ret];exact ⟨bnd,rfl,by simp only [Network.sign,Tiles.color,signed,color,bnd.1.1.2.1]⟩

theorem decode (k i n : Int) (x : Node) (v : ext k i n x) :
    obs k i n (ret k i x) ∧ send k (ret k i x) = x := by
  cases x with
  | low => exact ⟨(eLow ..).mp v,rfl⟩
  | high => exact ⟨(eHigh ..).mp v,by simp [ret,send]⟩
  | mid m d x =>
    have g := v.2
    simp [Network.mirror] at g;omega
  | lat => exact ⟨(eLat ..).mp v,by simp [send,ret]⟩

def functional (k i n : Int) : Match (obs k i n) (signed k) :=
  transport _ (ext k i n) _ Network.sign (send k) (ret k i)
    (encode k i n) (decode k i n) (Network.path k i n)

#print axioms functional
end Cell
end OPAC
namespace OPAC.Cell
instance (k : Int) (x : Cell) : Decidable (valid k x) := by
  cases x <;> simp only [valid,Intervals.reduced] <;> infer_instance
instance (k i n : Int) (x : Cell) : Decidable (slice k i n x) := by
  unfold slice;infer_instance
instance (k i n : Int) (y : Bool × Cell) : Decidable (obs k i n y) := by
  unfold obs;split <;> infer_instance
end OPAC.Cell
