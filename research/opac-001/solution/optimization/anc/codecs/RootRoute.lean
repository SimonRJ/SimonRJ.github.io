import Roots
namespace OPAC.PartitionDP
def firstBlock (rank : Bool) (n i : Nat) (m : Mode) (x : Symbol) : List Word :=
  match root rank n i m x with
  | none => []
  | some z => (allPaths rank n n z).map (List.cons x)
def roots (rank : Bool) (n i : Nat) (m : Mode) (t : Table) (x : Symbol) : Branch :=
  match root rank n i m x with
  | none => (x,⟨m,0,0,0,0⟩,0)
  | some z => (x,z,(lookup z t).1)
theorem selectRoot (rank : Bool) (n i : Nat) (m : Mode) (l : List Symbol) (j : Nat)
    (h : j<(l.flatMap (firstBlock rank n i m)).length) :
    ∃ x z r, (choose (l.map (roots rank n i m (row rank n n))) j).1=some (x,z,r) ∧
      root rank n i m x=some z ∧ r<(allPaths rank n n z).length ∧
      (l.flatMap (firstBlock rank n i m))[j]?=((allPaths rank n n z)[r]?).map (List.cons x) := by
  induction l generalizing j with
  | nil => simp at h
  | cons x l ih =>
    rw [List.flatMap_cons] at h ⊢
    rw [List.map_cons]
    cases e : root rank n i m x with
    | none =>
      have a : firstBlock rank n i m x=[] := by simp [firstBlock,e]
      simp only [a,List.nil_append] at h ⊢
      simpa [roots,e,choose] using ih j h
    | some z =>
      have c : roots rank n i m (row rank n n) x=(x,z,(allPaths rank n n z).length) := by
        simp only [roots,e,size]
        exact congrArg (fun j => (x,z,j)) (lookupEq z (nodes n) (spec rank n n) ((contains _ _).mpr (rootBound e).1))
      have a : firstBlock rank n i m x=(allPaths rank n n z).map (List.cons x) := by simp [firstBlock,e]
      rw [c,choose,a]
      rw [a,List.length_append,List.length_map] at h
      split
      · rename_i b
        refine ⟨x,z,j,rfl,e,b,?_⟩
        rw [List.getElem?_append_left (by simpa),List.getElem?_map]
      · rw [List.getElem?_append_right (by rw [List.length_map];omega),List.length_map]
        exact ih _ (by omega)

def fromIndex (rank : Bool) (n i : Nat) (m : Mode) (t : Table) (j : Nat) :=
  let args := choose ((symbols n).map (roots rank n i m t)) j
  match args.1 with
  | none => ([],0)
  | some (x,z,r) =>
    let a := readPath rank n t n z r
    (x::a.1,(rootSum rank n i m t).2+args.2+a.2)
def toIndex (rank : Bool) (n i : Nat) (m : Mode) (t : Table) : Word → Nat × Nat
| [] => (0,0)
| x::xs =>
  match root rank n i m x with
  | none => (0,0)
  | some z =>
    let args := before x ((symbols n).map (roots rank n i m t))
    let a := writePath rank n t z xs
    (args.1+a.1,(rootSum rank n i m t).2+args.2+a.2)

theorem roundTrip (rank : Bool) (n i : Nat) (m : Mode) (j : Nat) (v : j<(fibre rank n i m).length) :
    let t := (build rank n n).1
    let a := fromIndex rank n i m t j
    let b := toIndex rank n i m t a.1
    (fibre rank n i m)[j]?=some a.1 ∧ b.1=j ∧
      a.2≤(n+1)*actionCost n ∧ b.2≤(n+1)*actionCost n := by
  obtain ⟨x,z,r,u,e,h,w⟩ := selectRoot rank n i m (symbols n) j v
  have k := (rootBound e).1
  have f : fuel rank z≤n := by unfold fuel bounded at *;split <;> omega
  have d := readCorrect rank n n z k f (Nat.le_refl _) r h
  have g := inverse rank n n z k f (Nat.le_refl _) r h
  have b := (beforeCorrect _ (roots rank n i m (row rank n n))
    (by intro s;unfold roots;split <;> rfl) (distinctSymbols n) j x z r u).2
  have a := (countRoots rank n i m).2
  rw [(table rank n n).1] at a
  have l := beforeCost x ((symbols n).map (roots rank n i m (row rank n n)))
  have s := comparisons ((symbols n).map (roots rank n i m (row rank n n))) j
  rw [List.length_map,symSize] at l s
  have t := traversal rank n n z r
  rw [d] at w
  simp only [(table rank n n).1,fromIndex,u,toIndex,e,Nat.succ_mul n]
  refine ⟨w,?_,?_,?_⟩
  · rw [g.1];exact b
  · unfold actionCost at *;omega
  · dsimp only at g;unfold actionCost at *;omega
#print axioms roundTrip
theorem reverseTrip (rank : Bool) (n i : Nat) (m : Mode) (p : Word) (v : p∈fibre rank n i m) :
    let t := (build rank n n).1
    let a := toIndex rank n i m t p
    let b := fromIndex rank n i m t a.1
    a.1 < (fibre rank n i m).length ∧ b.1=p ∧
      a.2≤(n+1)*actionCost n ∧ b.2≤(n+1)*actionCost n := by
  obtain ⟨j,h,rfl⟩ := List.mem_iff_getElem.mp v
  obtain ⟨u,w,c,d⟩ := roundTrip rank n i m j h
  rw [List.getElem?_eq_getElem h] at u
  have z := Option.some.inj u
  dsimp only
  rw [z,w]
  exact ⟨h,rfl,d,c⟩
#print axioms reverseTrip
end OPAC.PartitionDP
