import Std
namespace OPAC.PartitionDP
-- Rank nodes store (remaining area, arm bound, leg bound, 0).
-- Crank nodes store (remaining area, u, v, current part size).
inductive Mode where | fixed | first | free deriving DecidableEq, Repr
open Mode
structure Node where
  mode : Mode
  r : Nat
  a : Nat
  b : Nat
  k : Nat
deriving DecidableEq, Repr
abbrev Symbol := Nat × Nat
def modes := [fixed, first, free]
def box (n : Nat) := List.range (n+1)
def symbols (n : Nat) := (box n).flatMap fun i => (box n).map fun j => (i,j)
def nodes (n : Nat) := modes.flatMap fun m =>
  (symbols n).flatMap fun x => (symbols n).map fun y => Node.mk m x.1 x.2 y.1 y.2
def bounded (n : Nat) (z : Node) := z.r ≤ n ∧ z.a ≤ n ∧ z.b ≤ n ∧ z.k ≤ n

theorem symbol_mem (n i j : Nat) : (i,j) ∈ symbols n ↔ i ≤ n ∧ j ≤ n := by
  simp [symbols,box,Nat.lt_succ_iff]
theorem contains (n : Nat) (z : Node) : z ∈ nodes n ↔ bounded n z := by
  rcases z with ⟨m,r,a,b,k⟩
  have e : m∈modes := by cases m <;> simp [modes]
  simp only [nodes,List.mem_flatMap,List.mem_map,Node.mk.injEq,Prod.exists]
  simp only [symbol_mem,bounded]
  grind

theorem uniform {α β : Type} (xs : List α) (f : α → List β) (m : Nat)
    (h : ∀ x, (f x).length=m) : (xs.flatMap f).length = xs.length*m := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,h,Nat.succ_mul,Nat.add_comm]
theorem symSize (n : Nat) : (symbols n).length=(n+1)^2 := by
  unfold symbols
  rw [uniform _ _ (n+1) (by simp [box])]
  simp [box,Nat.pow_two]
theorem stateSize (n : Nat) : (nodes n).length=3*(n+1)^4 := by
  unfold nodes
  rw [uniform _ _ ((n+1)^2*(n+1)^2) (by
    intro m;rw [uniform _ _ ((n+1)^2) (by simp [symSize]),symSize])]
  rw [←Nat.pow_add];rfl

def step (rank : Bool) (z : Node) (x : Symbol) : Option Node :=
  let (i,j) := x
  if (z.mode=fixed ∧ i≠j) ∨ (z.mode=first ∧ i>j) then none else
  let m := if i=j then z.mode else free
  if rank then
    if i<z.a ∧ j<z.b ∧ i+j+1≤z.r then some ⟨m,z.r-(i+j+1),i,j,0⟩ else none
  else
    if 2≤z.k ∧ (z.k≤z.a ∨ i=0) ∧ z.k*(i+j)≤z.r then
      some ⟨m,z.r-z.k*(i+j),z.a,z.b,z.k-1⟩ else none
def terminal (rank : Bool) (z : Node) : Bool :=
  decide (z.mode≠first ∧ (if rank then z.r=0 else z.k<2 ∧ (0<z.a ∨ z.r=0)))
def fuel (rank : Bool) (z : Node) := if rank then z.r else z.k
theorem decrease {n : Nat} {rank : Bool} {z w : Node} {x : Symbol}
    (h : bounded n z) (e : step rank z x = some w) :
    bounded n w ∧ fuel rank w < fuel rank z ∧ x ∈ symbols n := by
  rcases x with ⟨i,j⟩
  rw [symbol_mem]
  unfold bounded at *
  cases rank <;> simp [step,fuel] at e ⊢
  all_goals
    obtain ⟨_,u,rfl⟩ := e
    simp only
  · have := Nat.le_mul_of_pos_left (i+j) (show 0<z.k by omega)
    omega
  · omega

-- Reference count, with branches expanded recursively.
def spec (rank : Bool) (n : Nat) : Nat → Node → Nat
| 0,z => (terminal rank z).toNat
| d+1,z => (terminal rank z).toNat + ((symbols n).map fun x =>
    match step rank z x with
    | none => 0
    | some w => spec rank n d w).sum

def lookup (z : Node) : List (Node × Nat) → Nat × Nat
| [] => (0,1)
| (w,r)::t => if z=w then (r,1) else
  let a := lookup z t
  (a.1, a.2+1)

theorem lookupCost (z : Node) (xs : List (Node × Nat)) : (lookup z xs).2 ≤ xs.length+1 := by
  induction xs with
  | nil => simp [lookup]
  | cons a t ih => cases a;simp only [lookup,List.length_cons];split <;> simp <;> omega
theorem lookupEq (z : Node) (xs : List Node) (f : Node → Nat) (h : z ∈ xs) :
    (lookup z (xs.map fun w => (w,f w))).1 = f z := by
  induction xs with
  | nil => simp at h
  | cons a t ih =>
    simp only [List.map_cons,lookup]
    split
    · grind
    · exact ih (by grind)

def charge {α : Type} (xs : List α) (f : α → Nat × Nat) := (xs.map fun z => (f z).2).sum
theorem chargeBound {α : Type} (xs : List α) (f : α → Nat × Nat) (q : Nat)
    (h : ∀ x ∈ xs, (f x).2≤q) : charge xs f ≤ xs.length*q := by
  induction xs with
  | nil => simp [charge]
  | cons a t ih =>
    have w := ih (fun x u => h x (by simp [u]))
    have v := h a (by simp)
    simp only [charge,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
    omega

abbrev Table := List (Node × Nat)
def probe (rank : Bool) (t : Table) (z : Node) (x : Symbol) : Nat × Nat :=
  match step rank z x with
  | none => (0,2)
  | some w => let v := lookup w t; (v.1,v.2+2)
def update (rank : Bool) (n : Nat) (t : Table) (z : Node) :=
  let row := (symbols n).map (probe rank t z)
  ((terminal rank z).toNat+(row.map Prod.fst).sum, (row.map Prod.snd).sum+1)
def build (rank : Bool) (n : Nat) : Nat → Table × Nat
| 0 => ((nodes n).map fun z => (z,(terminal rank z).toNat),(nodes n).length)
| d+1 =>
  let t := build rank n d
  let cells := (nodes n).map fun z => (z,update rank n t.1 z)
  (cells.map (fun v => (v.1,v.2.1)), t.2+(cells.map (fun v => v.2.2)).sum)
def row (rank : Bool) (n d : Nat) := (nodes n).map fun z => (z,spec rank n d z)

theorem updateEq (rank : Bool) (n d : Nat) (z : Node) (h : bounded n z) :
    (update rank n (row rank n d) z).1 = spec rank n (d+1) z := by
  simp only [update,List.map_map,spec]
  congr 2
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply,probe]
  cases e : step rank z x with
  | none => rfl
  | some w =>
    exact lookupEq w (nodes n) (spec rank n d) ((contains n w).mpr (decrease h e).1)

def states (n : Nat) := 3*(n+1)^4
def cost (n : Nat) := (n+1)^2*(states n+3)+1

theorem updateCost (rank : Bool) (n d : Nat) (z : Node) :
    (update rank n (row rank n d) z).2 ≤ cost n := by
  have a := chargeBound (symbols n) (probe rank (row rank n d) z) (states n+3) (by
    intro x _
    unfold probe
    split
    · simp
    · rename_i w e
      have := lookupCost w (row rank n d)
      simp only [row,List.length_map,stateSize,states] at *
      omega)
  simp only [charge,symSize] at a
  simp only [cost,update,List.map_map,Function.comp_def]
  exact Nat.add_le_add_right a 1

theorem table (rank : Bool) (n d : Nat) :
    (build rank n d).1 = row rank n d ∧
    (build rank n d).2 ≤ states n + d*(states n*cost n) := by
  induction d with
  | zero => simp [build,row,spec,stateSize,states]
  | succ d ih =>
    simp only [build,ih.1,List.map_map,Function.comp_def]
    constructor
    · unfold row
      apply List.map_congr_left
      intro z h
      exact congrArg (fun i => (z,i)) (updateEq rank n d z ((contains n z).mp h))
    · have w := chargeBound (nodes n) (update rank n (row rank n d)) (cost n)
        (fun z _ => updateCost rank n d z)
      rw [show (nodes n).length=states n from stateSize _,charge] at w
      rw [Nat.succ_mul];omega

theorem stable (rank : Bool) (n d : Nat) (z : Node) (h : bounded n z) (a : fuel rank z ≤ d) :
    spec rank n (d+1) z = spec rank n d z := by
  induction d generalizing z with
  | zero =>
    have blank : ∀ x, step rank z x=none := by
      intro x;cases eq : step rank z x with
      | none => rfl
      | some w => have := (decrease h eq).2.1;omega
    simp [spec,blank]
    generalize symbols n=l;induction l <;> simp_all
  | succ d ih =>
    rw [spec];conv => rhs;rw [spec]
    congr 2
    apply List.map_congr_left
    intro x _
    cases e : step rank z x with
    | none => rfl
    | some w =>
      obtain ⟨v,l,_⟩ := decrease h e
      exact ih w v (by omega)

theorem exactCount (rank : Bool) (n : Nat) (z : Node) (h : bounded n z) :
    let a := lookup z (build rank n n).1
    a.1 = spec rank n n z ∧ a.2 ≤ states n+1 ∧ spec rank n (n+1) z = a.1 := by
  simp only [(table rank n n).1]
  have e := lookupEq z (nodes n) (spec rank n n) ((contains n z).mpr h)
  have u := lookupCost z (row rank n n)
  rw [row,List.length_map,stateSize] at u
  exact ⟨e,u,(stable rank n n z h (by unfold fuel bounded at *;split <;> omega)).trans e.symm⟩

theorem specBound (rank : Bool) (n d : Nat) (z : Node) :
    spec rank n d z ≤ ((n+1)^2+1)^d := by
  induction d generalizing z with
  | zero => rw [spec,Nat.pow_zero];cases terminal rank z <;> decide
  | succ d ih =>
    let q := (n+1)^2+1
    let f (x : Symbol) := match step rank z x with
      | none => 0
      | some w => spec rank n d w
    have e := chargeBound (symbols n) (fun x => (0,f x)) (q^d) (by
      intro x _;simp only [f];split
      · exact Nat.zero_le _
      · exact ih _)
    rw [charge,symSize] at e
    have t : (terminal rank z).toNat ≤ q^d := by
      apply Nat.le_trans _ (Nat.one_le_pow d q (by unfold q;omega))
      cases terminal rank z <;> decide
    rw [spec,Nat.pow_succ',Nat.add_mul,Nat.one_mul,Nat.add_comm (_*_)]
    exact Nat.add_le_add t e
theorem bits (rank : Bool) (n d : Nat) (z : Node) :
    spec rank n d z ≤ 2^((2*n+1)*d) := by
  apply Nat.le_trans (specBound rank n d z)
  rw [Nat.pow_mul];apply Nat.pow_le_pow_left
  have t : n+1 ≤ 2^n := by
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ];omega
  have u := Nat.pow_le_pow_left t 2
  rw [←Nat.pow_mul,Nat.mul_comm n] at u
  rw [Nat.pow_succ 2 (2*n)];have := Nat.one_le_pow (2*n) 2 (by decide);omega
#print axioms bits
#print axioms table
#print axioms exactCount
end OPAC.PartitionDP
