import Boundary
import DP

namespace OPAC.Grid.Work
/-! This is a count of mathematical operations. A recorded query charges one
    lookup and a walk with as many transitions as there are bits in the query.
    A nontrivial step of extend charges one call to corner. The counts exclude
    allocation, the bit cost of integer arithmetic and the encoding of shapes. -/

-- The table shape follows just from the three array constructors.
private def form (p n : Nat)
    (fill : Nat → DP.Table → Nat → DP.Row → Fin p → Nat × Nat) : DP.Table :=
  (n+2).fold (fun i _ t => t.push
    ((n+1).fold (fun j _ row => row.push (Array.ofFn (fill i t j row))) #[])) #[]

def dimensions (p n : Nat) (t : DP.Table) :=
  t.size=n+2 ∧ ∀ row ∈ t, row.size=n+1 ∧ ∀ c ∈ row, c.size=p

def entries (t : DP.Table) :=
  (t.toList.map fun row => (row.toList.map fun c => 2*c.size).sum).sum

private theorem layer {α : Type} (f : Nat → Array α → α) (cost : α → Nat) (P : α → Prop)
    (k : Nat) (h : ∀ i a, P (f i a) ∧ cost (f i a)=k) (m : Nat) :
    let a := m.fold (fun i _ t => t.push (f i t)) #[]
    a.size=m ∧ (∀ x ∈ a, P x) ∧ (a.toList.map cost).sum=k*m := by
  induction m with
  | zero => simp
  | succ m ih =>
    dsimp only at ih ⊢
    rw [Nat.fold_succ,Array.size_push,ih.1]
    refine ⟨rfl,?_,?_⟩
    · intro x e
      rcases Array.mem_push.mp e with r|rfl
      · exact ih.2.1 _ r
      · exact (h _ _).1
    · rw [Array.toList_push,List.map_append,List.sum_append,ih.2.2]
      simp [fun i a => (h i a).2,Nat.mul_succ]

private theorem formSize (p n : Nat)
    (fill : Nat → DP.Table → Nat → DP.Row → Fin p → Nat × Nat) :
    dimensions p n (form p n fill) ∧ entries (form p n fill)=2*p*(n+1)*(n+2) := by
  let f := fun i t => (n+1).fold
    (fun j _ (row : DP.Row) => row.push (Array.ofFn (fill i t j row))) #[]
  let cost := fun row : DP.Row => (row.toList.map fun c => 2*c.size).sum
  let P := fun row : DP.Row => row.size=n+1 ∧ ∀ c ∈ row, c.size=p
  have z (i : Nat) (t : DP.Table) : P (f i t) ∧ cost (f i t)=2*p*(n+1) := by
    have y := layer (fun j row => Array.ofFn (fill i t j row))
      (fun c => 2*c.size) (fun c => c.size=p) (2*p) (by intros;simp) (n+1)
    exact ⟨⟨y.1,y.2.1⟩,y.2.2⟩
  have t := layer f cost P (2*p*(n+1)) z (n+2)
  exact ⟨⟨t.1,t.2.1⟩,t.2.2⟩

theorem tableSize (p n : Nat) :
    dimensions p n (DP.table p n) ∧ entries (DP.table p n)=2*p*(n+1)*(n+2) := by
  apply formSize

-- Instrument the three boundary routines and prove erasure alongside cost.
def origin (a : Weight) : Word → List Nat × List Word
| [] => ([a []],[[]])
| i::u =>
  let t := origin a u
  (a (i::u)::t.1,(i::u)::t.2)

def column (j : Bool) (q : Nat) : Word → List Nat → List Nat × Nat
| [],_ => ([q],0)
| i::u,x::m::z =>
  let t := column j q u (m::z)
  (corner (i==j) m x (t.1.headD 0)::t.1,t.2+1)
| _,_ => ([],0)

def sweep (b : Weight) (x : Word) : Nat → Word → List Nat → Word × List Word × Nat
| 0,v,_ => (v,[],0)
| f+1,v,z =>
    let t := column true (b (true::v)) x z
    if t.1.headD 0=1 then
      let r := sweep b x f (true::v) t.1
      (r.1,(true::v)::r.2.1,t.2+r.2.2)
    else
      let u := column false (b (false::v)) x z
      let r := sweep b x f (false::v) u.1
      (r.1,(true::v)::(false::v)::r.2.1,t.2+u.2+r.2.2)

def steps (qs : List Word) := (qs.map List.length).sum

theorem startWork (a : Weight) (x : Word) :
    let y := origin a x
    y.1=start a x ∧ y.1.length=x.length+1 ∧ y.2.length=x.length+1 ∧
    (∀ w ∈ y.2, w.length≤x.length) ∧ 2*steps y.2=x.length*(x.length+1) := by
  induction x with
  | nil => simp [origin,start,steps]
  | cons i x ih =>
    obtain ⟨e,l,r,t,q⟩ := ih
    simp only [origin,start,List.length_cons,List.mem_cons]
    refine ⟨by rw [e],by omega,by omega,?_,?_⟩
    · rintro w (rfl|u)
      · simp
      · exact Nat.le.step (t _ u)
    · unfold steps at *
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.mul_succ] at q ⊢;omega

theorem extendWork (j : Bool) (q : Nat) (x : Word) (z : List Nat) :
    let t := column j q x z
    t.1=extend j q x z ∧ t.2≤x.length ∧
      (z.length=x.length+1 → t.2=x.length ∧ t.1.length=x.length+1) := by
  induction x generalizing z with
  | nil => simp [column,extend]
  | cons i x ih =>
    match z with
    | [] | [_] => simp [column,extend]
    | u::m::z =>
      obtain ⟨e,l,r⟩ := ih (m::z)
      simp only [column,extend,List.length_cons]
      refine ⟨by rw [e],by omega,?_⟩
      intro a
      rw [List.length_cons] at r
      obtain ⟨b,c⟩ := r (by omega)
      exact ⟨by omega,by omega⟩

theorem buildWork (b : Weight) (x : Word) (f : Nat) (v : Word) (z : List Nat) :
    let y := sweep b x f v z
    y.1=buildWord b x f v z ∧ y.1.length=v.length+f ∧
    y.2.1.length≤2*f ∧ (∀ w ∈ y.2.1, w.length≤v.length+f) ∧
    y.2.2≤2*f*x.length ∧ steps y.2.1≤f*(2*v.length+f+1) := by
  induction f generalizing v z with
  | zero => simp [sweep,buildWord,steps]
  | succ f ih =>
    obtain ⟨e,t,_⟩ := extendWork true (b (true::v)) x z
    obtain ⟨g,u,_⟩ := extendWork false (b (false::v)) x z
    rw [sweep,buildWord]
    dsimp only
    rw [← e,← g]
    split
    · obtain ⟨l,d,a,w,c,r⟩ := ih (true::v) (column true (b (true::v)) x z).1
      simp only [List.length_cons] at d w r ⊢
      refine ⟨l,by omega,by omega,?_,?_,?_⟩
      · intro y m
        rcases List.mem_cons.mp m with rfl|m
        · simp
        · have := w _ m;omega
      · rw [Nat.mul_add 2 f 1,Nat.add_mul];omega
      · unfold steps at *
        simp only [List.map_cons,List.sum_cons,List.length_cons]
        simp only [Nat.succ_mul,Nat.mul_add,Nat.mul_one] at r ⊢
        omega
    · obtain ⟨l,d,a,w,c,r⟩ := ih (false::v) (column false (b (false::v)) x z).1
      simp only [List.length_cons] at d w r ⊢
      refine ⟨l,by omega,by omega,?_,?_,?_⟩
      · intro y m
        rcases List.mem_cons.mp m with rfl|m
        · simp
        rcases List.mem_cons.mp m with rfl|m
        · simp
        · have := w _ m;omega
      · rw [Nat.mul_add 2 f 1,Nat.add_mul];omega
      · unfold steps at *
        simp only [List.map_cons,List.sum_cons,List.length_cons]
        simp only [Nat.succ_mul,Nat.mul_add,Nat.mul_one] at r ⊢
        omega

def trace (a b : Weight) (d : Nat) (x : Word) :=
  let t := origin a x
  let y := sweep b x d [] t.1
  (y.1,t.2++y.2.1,y.2.2)

theorem sendWork (a b : Weight) (d : Nat) (x : Word) (h : x.length=d) :
    let t := trace a b d x
    t.1=send a b d x ∧ t.1.length=d ∧ t.2.1.length≤3*d+1 ∧
    (∀ w ∈ t.2.1, w.length≤d) ∧ t.2.2≤2*d*d ∧ 2*steps t.2.1≤3*(d*(d+1)) := by
  obtain ⟨e,_,m,r,z⟩ := startWork a x
  obtain ⟨l,w,o,j,c,k⟩ := buildWork b x d [] (origin a x).1
  simp only [trace,List.length_nil,Nat.zero_add,Nat.mul_zero] at w j k ⊢
  rw [h] at c m r z
  refine ⟨by rw [l,e,send],w,?_,?_,c,?_⟩
  · rw [List.length_append];omega
  · intro t y
    rcases List.mem_append.mp y with u|u
    · exact r t u
    · exact j t u
  · unfold steps at *
    rw [List.map_append,List.sum_append];omega

#print axioms tableSize
#print axioms startWork
#print axioms extendWork
#print axioms buildWork
#print axioms sendWork
end OPAC.Grid.Work
