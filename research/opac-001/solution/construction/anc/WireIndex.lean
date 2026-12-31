import DirectMain
import Recorded
/-! How a packed table is read against the signed map.
Index order: the vertices of side r are `cls s n r`, the partitions of n with rank residue r in the order of
`OPAC.parts`. Port i of vertex number x is z = x*d+i. Direction: the forward table sends side r to side r+1,
so entry z of block r is y*d+j when the wire from port i of x ends at port j of vertex y of side r+1.
The backward table is the same wire read from side r+1. Reflection: entry x of block r of the j table is the
number, in side -r, of the conjugate of vertex x of side r. All blocks are little-endian in 16-bit fields. -/
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
def cls (s : Bool) (n r : Nat) : List Shape := (parts n).filter fun x => rankMod (modN s) x==r
def signedWire (s : Bool) (n : Nat) (h : good s n) (r : Nat) : Label → Label :=
  (labelledMatch s n (r+inc s) h).run
def encode (l : List Shape) (d : Nat) (y : Label) : Nat := l.idxOf y.1*d+y.2
/-- Header, class sizes and the size of each packed block. -/
def fields (s : Bool) (n : Nat) (t : Table) : Bool :=
  t.p==modN s && t.d==deg s && (List.range t.p).all (fun r => (cls s n r).length==t.k) &&
  decide (t.k*t.d<65535) &&
  decide (t.f<2^(16*(t.p*t.k*t.d))) && decide (t.g<2^(16*(t.p*t.k*t.d))) &&
  decide (t.j<2^(16*(t.p*t.k)))
def mirrors (s : Bool) (n : Nat) (t : Table) : Bool :=
  (List.range t.p).all fun r => (List.range t.k).all fun x =>
    ((cls s n ((t.p-r)%t.p))[at16 t.j (r*t.k+x)]? == ((cls s n r)[x]?.map conjugate))
theorem memCls (s : Bool) (n r : Nat) (b : r<modN s) (x : Shape) : x ∈ cls s n r ↔ fiber s n r x := by
  unfold cls fiber
  rw [List.mem_filter,partsEq]
  cases s <;> simp [rankMod,modN,p] at b ⊢ <;> grind
theorem clsNodup (s : Bool) (n r : Nat) : (cls s n r).Nodup :=
  List.Pairwise.filter _ (OPAC.unique (2*n+1) n n (by omega))
/-- The signed wire joins the two sides, keeps the label in range and is its own inverse. -/
theorem wireSpec (s : Bool) (n : Nat) (h : good s n) (r : Nat) (b : r<modN s) (x : Shape) (i : Nat)
    (m : x ∈ cls s n r) (l : i<deg s) :
    (signedWire s n h r (x,i)).1 ∈ cls s n ((r+1)%modN s) ∧ (signedWire s n h r (x,i)).2<deg s ∧
    signedWire s n h r (signedWire s n h r (x,i))=(x,i) := by
  have fx := (memCls s n r b x).mp m
  have c := classEq s n r
  have side : onSide s n r (x,i) := ⟨fx,l⟩
  obtain ⟨u,e,t⟩ := (labelledMatch s n (r+inc s) h).spec (x,i) ((c _).1.mpr (.inl side))
  change signedWire s n h r (signedWire s n h r (x,i))=(x,i) at e
  change pureP s n (r+inc s) (signedWire s n h r (x,i)) at u
  change pureC s (r+inc s) (signedWire s n h r (x,i))%2≠_ at t
  generalize signedWire s n h r (x,i)=y at *
  rcases (c y).1.mp u with a|a
  · rw [(c y).2.1 a,(c (x,i)).2.1 side] at t;exact (t rfl).elim
  · refine ⟨(memCls s n _ (Nat.mod_lt _ (positive s)) y.1).mpr ?_,a.2,e⟩
    obtain ⟨v,w,q⟩ := a.1
    refine ⟨v,w,q.trans ?_⟩
    cases s <;> simp [modN,p] <;> omega
/-- Every stored field equals the signed map, forwards and backwards, auxiliary labels included. -/
def Agrees (s : Bool) (n : Nat) (h : good s n) (t : Table) : Prop :=
  fields s n t=true ∧ mirrors s n t=true ∧ ∀ r, r<t.p → ∀ x ∈ cls s n r, ∀ i, i<t.d →
    raw t r false (encode (cls s n r) t.d (x,i))=
      encode (cls s n ((r+1)%t.p)) t.d (signedWire s n h r (x,i)) ∧
    raw t r true (encode (cls s n ((r+1)%t.p)) t.d (signedWire s n h r (x,i)))=
      encode (cls s n r) t.d (x,i)
/-- One row of wires: side, vertex, and the ends of its ports in order. -/
abbrev Row := Nat × Shape × List Label
def rowTrue (s : Bool) (n : Nat) (h : good s n) (q : Row) : Prop :=
  (List.range (deg s)).map (fun i => signedWire s n h q.1 (q.2.1,i))=q.2.2
def rowStored (s : Bool) (n : Nat) (t : Table) (q : Row) : Bool :=
  let a := cls s n q.1
  let b := cls s n ((q.1+1)%t.p)
  q.2.2.zipIdx.all fun (y,i) =>
    raw t q.1 false (encode a t.d (q.2.1,i))==encode b t.d y &&
    raw t q.1 true (encode b t.d y)==encode a t.d (q.2.1,i)
def rowKeys (s : Bool) (n : Nat) : List (Nat × Shape) :=
  (List.range (modN s)).flatMap fun r => (cls s n r).map (r,·)
/-- Rows proved one at a time, plus one cheap comparison with the packed integers, give agreement. -/
theorem assemble {s : Bool} {n : Nat} {h : good s n} {t : Table} (R : List Row)
    (f : fields s n t=true) (m : mirrors s n t=true)
    (keys : R.map (fun q => (q.1,q.2.1))=rowKeys s n)
    (stored : R.all (rowStored s n t)=true) (rows : ∀ q ∈ R, rowTrue s n h q) : Agrees s n h t := by
  refine ⟨f,m,?_⟩
  have hd : t.p=modN s ∧ t.d=deg s := by
    simp only [fields,Bool.and_eq_true,beq_iff_eq] at f;grind
  intro r b x mx i l
  have k : (r,x) ∈ R.map (fun q => (q.1,q.2.1)) := by
    rw [keys]
    exact List.mem_flatMap.mpr ⟨r,List.mem_range.mpr (hd.1 ▸ b),List.mem_map.mpr ⟨x,mx,rfl⟩⟩
  obtain ⟨⟨a,c,ys⟩,mq,e⟩ := List.mem_map.mp k
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl,rfl⟩ := e
  have rt : (List.range (deg s)).map (fun i => signedWire s n h a (c,i))=ys := rows _ mq
  have st := List.all_eq_true.mp stored _ mq
  have mem : (signedWire s n h a (c,i),i) ∈ ys.zipIdx := by
    rw [List.mk_mem_zipIdx_iff_getElem?,←rt]
    simp [List.getElem?_range (hd.2 ▸ l)]
  have q := List.all_eq_true.mp st _ mem
  simpa using q
#print axioms wireSpec
#print axioms assemble
end Logged
