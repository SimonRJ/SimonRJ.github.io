import OrderedPath
namespace OPAC.PartitionDP
open Mode
-- The zero fibre is split by the mode. For a strictly positive
-- absolute weight use free mode.
def root (rank : Bool) (n i : Nat) (m : Mode) (x : Symbol) : Option Node :=
  let (a,b) := x
  if (i=0 ↔ m=free) then none
  else if rank then
    if a=b+i ∧ a+b+1≤n then some ⟨m,n-(a+b+1),a,b,0⟩ else none
  else
    if b=a+i ∧ (a>0 ∨ 2≤b) ∧ a*b+a+b≤n then some ⟨m,n-(a*b+a+b),a,b,b⟩ else none

theorem rootBound {rank : Bool} {n i : Nat} {m : Mode} {x : Symbol} {z : Node}
    (e : root rank n i m x=some z) : bounded n z ∧ x∈symbols n := by
  rcases x with ⟨a,b⟩
  cases rank <;> simp [root] at e <;> obtain ⟨_,_,rfl⟩ := e <;>
    simp only [bounded,symbol_mem] <;> omega

def fibre (rank : Bool) (n i : Nat) (m : Mode) : List Word :=
  (symbols n).flatMap fun x =>
    match root rank n i m x with
    | none => []
    | some z => (allPaths rank n n z).map (List.cons x)
theorem uniquePaths (rank : Bool) (n i : Nat) (m : Mode) : (fibre rank n i m).Nodup := by
  apply disjointBlocks (distinctSymbols n)
  · intro x;split
    · simp
    · exact injectiveMap (PartitionDP.distinct _ _ _ _) _ (by simp)
  · intro x y p u v
    split at u <;> split at v <;> simp at u v <;> grind

theorem fibreSpec (rank : Bool) (n i : Nat) (m : Mode) (x : Symbol) (p : Word) :
    x::p ∈ fibre rank n i m ↔ ∃ z, root rank n i m x=some z ∧ accept rank z p := by
  rw [fibre,List.mem_flatMap]
  constructor
  · rintro ⟨y,_,u⟩
    split at u
    · simp at u
    · rename_i z e
      obtain ⟨l,v,g⟩ := List.mem_map.mp u
      cases g
      have h := (rootBound e).1
      exact ⟨z,e,(enumerates rank n n z h (by unfold bounded fuel at *;split <;> omega) _).mp v⟩
  · rintro ⟨z,e,v⟩
    obtain ⟨h,a⟩ := rootBound e
    refine ⟨x,a,?_⟩
    rw [e]
    exact List.mem_map.mpr ⟨_,(enumerates rank n n z h (by unfold bounded fuel at *;split <;> omega) _).mpr v,rfl⟩

def rootProbe (rank : Bool) (n i : Nat) (m : Mode) (t : Table) (x : Symbol) :=
  match root rank n i m x with
  | none => (0,2)
  | some z => let v := lookup z t; (v.1,v.2+2)

def rootSum (rank : Bool) (n i : Nat) (m : Mode) (t : Table) :=
  let f := rootProbe rank n i m t
  (((symbols n).map fun x => (f x).1).sum,charge (symbols n) f)

theorem countRoots (rank : Bool) (n i : Nat) (m : Mode) :
    let r := rootSum rank n i m (build rank n n).1
    r.1 = (fibre rank n i m).length ∧ r.2 ≤ cost n := by
  simp only [rootSum,fibre,List.length_flatMap]
  constructor
  · congr 1
    apply List.map_congr_left
    intro x _
    simp only [rootProbe]
    cases e : root rank n i m x with
    | none => rfl
    | some z => simp [(exactCount rank n z (rootBound e).1).1,size]
  · have u := chargeBound (symbols n) (rootProbe rank n i m (build rank n n).1) (states n+3)
      (by
        intro x _;unfold rootProbe;split
        · simp
        · rename_i z e;have h := (exactCount rank n z (rootBound e).1).2.1
          dsimp;omega)
    rw [symSize] at u
    unfold cost;omega

def keys (n : Nat) : List (Nat × Mode) := (0,fixed)::(0,first)::((List.range n).map fun i => (i+1,free))
def preload (rank : Bool) (n : Nat) :=
  let t := build rank n n
  let a := (keys n).map fun k => rootSum rank n k.1 k.2 t.1
  (a.map Prod.fst,t.2+(a.map Prod.snd).sum)
theorem histogram (rank : Bool) (n : Nat) :
    (preload rank n).1=((keys n).map fun k => (fibre rank n k.1 k.2).length) ∧
    (preload rank n).2 ≤ states n+n*(states n*cost n)+(n+2)*cost n := by
  simp only [preload,List.map_map,Function.comp_def]
  constructor
  · apply List.map_congr_left;intro k _;exact (countRoots _ _ _ _).1
  · have h := chargeBound (keys n) (fun k => rootSum rank n k.1 k.2 (build rank n n).1) (cost n)
      (fun k _ => (countRoots _ _ _ _).2)
    rw [show (keys n).length=n+2 by simp [keys],charge] at h
    exact Nat.add_le_add (table rank n n).2 h
#print axioms histogram
#print axioms fibreSpec
#print axioms uniquePaths
end OPAC.PartitionDP
