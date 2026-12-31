import Conversion
namespace OPAC.CrankPath
open Crank
structure Frame where
  u : Nat
  v : Nat
  left : Shape
  right : Shape

def fields : Data → Nat × Nat × Shape × Shape
| .edge u a true => (0,u,[],a)
| .edge u a false => (u,0,a,[])
| .core u a v b _ => (u,v,a,b)

def pack (d : Data) :=
  let (u,v,a,b) := fields d
  let k := max u v - 1
  Frame.mk u v (digits k a) (digits k b)

def restore (n : Nat) (p : Frame) : Data :=
  let k := max p.u p.v - 1
  let a := unpack k p.left
  let b := unpack k p.right
  if p.u=0 then .edge p.v b true
  else if p.v=0 then .edge p.u a false
  else .core p.u a p.v b (n-(p.u*p.v+p.u+p.v+a.sum+b.sum))

def flip (p : Frame) := Frame.mk p.v p.u p.right p.left
theorem mirror (d : Data) : pack d.reflect=flip (pack d) := by
  cases d with
  | edge u a side => cases side <;> simp [Data.reflect,pack,fields,flip]
  | core u a v b e => simp [Data.reflect,pack,fields,flip,Nat.max_comm]

theorem widen {i k : Nat} {a : Shape} (h : Bare i a) (e : i≤k) : Bare k a :=
  ⟨mono h.1 e,h.2⟩

theorem bounds (d : Data) (h : d.ok) :
    let (u,v,a,b) := fields d
    let k := max u v - 1
    Bare (k+1) a ∧ Bare (k+1) b ∧ k≤d.size ∧ a.sum≤d.size ∧ b.sum≤d.size := by
  cases d with
  | edge u a side =>
    obtain ⟨w,g⟩ := h
    have e := widen g (show u≤u-1+1 by omega)
    have empty : Bare (u-1+1) [] := ⟨trivial,by simp⟩
    cases side <;> simp [fields,Data.size,e,empty]
    all_goals omega
  | core u a v b e =>
    obtain ⟨l,f,r,g⟩ := h
    simp only [fields,Data.size]
    exact ⟨widen f (by omega),widen g (by omega),by omega,by omega,by omega⟩
theorem dataBack (d : Data) (h : d.ok) : restore d.size (pack d)=d := by
  have t := bounds d h
  cases d with
  | edge u a side =>
    have p : u≠0 := by have := h.1;omega
    cases side <;> simp only [fields] at t <;> simp only [restore,pack,fields,p,ite_true,ite_false,
      (inverse _ _ t.1).2,(inverse _ _ t.2.1).2]
  | core u a v b e =>
    obtain ⟨l,f,r,g⟩ := h
    simp only [fields] at t
    simp only [restore,pack,fields, Nat.ne_of_gt l, Nat.ne_of_gt r,ite_false,
      (inverse _ _ t.1).2,(inverse _ _ t.2.1).2,Data.size]
    congr 1;omega

def charge (d : Data) :=
  let (u,v,a,b) := fields d
  let k := max u v - 1
  (readCost k a+emitCost k (digits k a))+(readCost k b+emitCost k (digits k b))

theorem crankRoundTrip (x : Shape) (h : IsPart x) (big : 2≤x.sum) :
    let d := Data.encode x
    (restore x.sum (pack d)).rows=x ∧
    (pack d).left.length=(pack d).right.length ∧
    charge d ≤ 2*(2+x.sum*(4*x.sum+6)) := by
  obtain ⟨v,b,s⟩ := Data.encodeSpec h big
  have z := bounds _ v
  rw [s] at z
  dsimp only
  refine ⟨by rw [←s,dataBack _ v,b],?_⟩
  unfold pack charge
  generalize fields (Data.encode x)=w at *
  rcases w with ⟨u,t,a,c⟩
  dsimp only at *
  rw [(inverse _ _ z.1).1,(inverse _ _ z.2.1).1,Nat.two_mul]
  exact ⟨rfl,Nat.add_le_add (digitRoundTrip _ _ _ z.1 z.2.2.2.1 z.2.2.1).2
    (digitRoundTrip _ _ _ z.2.1 z.2.2.2.2 z.2.2.1).2⟩
#print axioms crankRoundTrip
#print axioms mirror
end OPAC.CrankPath
