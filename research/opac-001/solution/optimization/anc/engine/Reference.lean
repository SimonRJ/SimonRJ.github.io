import Execute
/-! `execute` reads a partition through prefix-count tables. Here is the same map
written with the ordered fibre lists themselves. Kernel checked for every partition,
both statistics and both directions, it gives other implementations a short
specification to be compared with. It makes no statement about Python. -/
namespace OPAC.Engine
open PartitionDP

/-- Fibre lists in `keys` order, for sharing between inputs of one size. -/
def lists (r : Bool) (n : Nat) : List (List Word) := (keys n).map fun k => fibre r n k.1 k.2
def slot (k : Key) : Nat := if k.w=0 then (if k.paired then 1 else 0) else k.w+1
def pick (t : List (List Word)) (k : Key) : List Word := t[slot k]?.getD []

def reference (r forward : Bool) (h n : Nat) (t : List (List Word)) (d : List Block) (x : Shape) :
    Option Shape :=
  let z := orientPath r (raw r n x)
  match (move h d forward ⟨z.1,z.2.1,(pick t z.1).idxOf z.2.2⟩).1 with
  | none => none
  | some a => ((pick t a.key)[a.idx]?).map fun p =>
      (emit r n (if a.rev then RankPath.swap p else p)).1

/-- The deck computed from the list lengths. -/
def table (r : Bool) (h n : Nat) := (deck ((lists r n).map List.length) n h).1

theorem smallKey {r : Bool} {n i : Nat} {m : Mode} {p : Word} (v : p∈fibre r n i m) : i≤n := by
  obtain ⟨⟨a,b⟩,_,g⟩ := List.mem_flatMap.mp v
  cases e : root r n i m (a,b) with
  | none => simp [e] at g
  | some z =>
    cases r <;> simp [root] at e <;> obtain ⟨_,⟨_,_⟩,_⟩ := e <;> omega

theorem picked (r : Bool) (n : Nat) (k : Key) : pick (lists r n) k=fibre r n k.w k.mode := by
  obtain ⟨w,p⟩ := k
  cases w with
  | zero => cases p <;> simp [pick,slot,lists,keys,Key.mode]
  | succ w =>
    by_cases u : w<n
    · simp [pick,slot,lists,keys,Key.mode,u]
    · have a : pick (lists r n) ⟨w+1,p⟩=[] := by simp [pick,slot,lists,keys,u]
      rw [a]
      symm
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x m
      have := smallKey m
      dsimp only at this;omega

theorem tableEq (r : Bool) (h n : Nat) : table r h n=(deck (preload r n).1 n h).1 := by
  rw [(histogram r n).1,table,lists,List.map_map];rfl

theorem indexEq (r : Bool) (n i : Nat) (m : Mode) (p : Word) (v : p∈fibre r n i m) :
    (toIndex r n i m (build r n n).1 p).1=(fibre r n i m).idxOf p := by
  obtain ⟨a,b,_,_⟩ := reverseTrip r n i m p v
  have c := (roundTrip r n i m _ a).1
  rw [b] at c
  obtain ⟨u,w⟩ := List.getElem?_eq_some_iff.mp c
  have z := (uniquePaths r n i m).idxOf_getElem _ u
  rw [w] at z
  exact z.symm

/-- The table evaluator and the list specification return the same diagram. -/
theorem executeReference (r f : Bool) (h : Nat) (x : Shape) (v : IsPart x) (big : 2≤x.sum) :
    (execute r f h x).1=reference r f h x.sum (lists r x.sum) (table r h x.sum) x := by
  have e : (readInput r x.sum x (build r x.sum x.sum).1).1=
      ⟨(orientPath r (raw r x.sum x)).1,(orientPath r (raw r x.sum x)).2.1,
       (pick (lists r x.sum) (orientPath r (raw r x.sum x)).1).idxOf (orientPath r (raw r x.sum x)).2.2⟩ := by
    obtain ⟨ne,_⟩ := codec r x.sum x v rfl big
    unfold readInput
    dsimp only
    congr 1
    rw [picked]
    apply indexEq
    generalize q : raw r x.sum x=p at *
    cases p with
    | nil => exact (ne rfl).elim
    | cons y p => exact oriented r x.sum y.1 y.2 p ⟨x,v,rfl,q⟩ big
  unfold execute reference
  dsimp only
  rw [e,tableEq]
  cases (move h _ f _).1 with
  | none => rfl
  | some a =>
    simp only [finish,writeOutput]
    rw [(countRoots r x.sum a.key.w a.key.mode).1,picked]
    split
    · rename_i g
      rw [(roundTrip r x.sum a.key.w a.key.mode a.idx g).1]
      rfl
    · rename_i g
      rw [List.getElem?_eq_none (by omega)]
      rfl
#print axioms executeReference
end OPAC.Engine
