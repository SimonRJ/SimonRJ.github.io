import PartitionDP
namespace OPAC.PartitionDP
theorem disjointBlocks {α β : Type} {l : List α} (a : l.Nodup) (f : α → List β)
    (u : ∀ x, (f x).Nodup) (sep : ∀ i j x, x∈f i → x∈f j → i=j) : (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.nodup_cons] at a
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨u i,ih a.2,?_⟩
    intro x hx y hy eq
    obtain ⟨j,hj,v⟩ := List.mem_flatMap.mp hy
    subst y
    exact a.1 ((sep i j x hx v).symm ▸ hj)
theorem injectiveMap {α β : Type} {l : List α} (h : l.Nodup)
    (f : α → β) (inj : ∀ x y, f x=f y → x=y) : (l.map f).Nodup :=
  List.pairwise_map.mpr (h.imp (fun {x y} e q => e (inj x y q)))
theorem distinctSymbols (n : Nat) : (symbols n).Nodup := by
  apply disjointBlocks List.nodup_range
  · intro i;exact injectiveMap List.nodup_range _ (by simp)
  · simp;grind

abbrev Word := List Symbol
def accept (rank : Bool) : Node → Word → Prop
| z,[] => terminal rank z=true
| z,x::xs => ∃ w, step rank z x=some w ∧ accept rank w xs

def start (rank : Bool) (z : Node) : List Word := if terminal rank z then [[]] else []
def block (rank : Bool) (z : Node) (g : Node → List Word) (x : Symbol) :=
  match step rank z x with
  | none => []
  | some w => (g w).map (List.cons x)
def allPaths (rank : Bool) (n : Nat) : Nat → Node → List Word
| 0,z => start rank z
| d+1,z => start rank z ++ (symbols n).flatMap (block rank z (allPaths rank n d))

theorem inBlock (rank : Bool) (z : Node) (g : Node → List Word) (x : Symbol) (p : Word) :
    p ∈ block rank z g x ↔ ∃ w xs, step rank z x=some w ∧ xs∈g w ∧ x::xs=p := by
  unfold block;cases step rank z x <;> simp
theorem distinct (rank : Bool) (n d : Nat) (z : Node) : (allPaths rank n d z).Nodup := by
  induction d generalizing z with
  | zero => unfold allPaths start;split <;> simp
  | succ d ih =>
    rw [allPaths,List.nodup_append]
    refine ⟨by unfold start;split <;> simp,?_,?_⟩
    · apply disjointBlocks (distinctSymbols n)
      · intro x;unfold block;split
        · simp
        · exact injectiveMap (ih _) _ (by simp)
      · intro i j p u v
        rw [inBlock] at u v
        grind
    · intro a h b l e
      obtain ⟨x,_,r⟩ := List.mem_flatMap.mp l
      rw [inBlock] at r
      unfold start at h;split at h <;> simp at h <;> grind

theorem enumerates (rank : Bool) (n d : Nat) (z : Node) (h : bounded n z)
    (a : fuel rank z ≤ d) (p : Word) :
    p ∈ allPaths rank n d z ↔ accept rank z p := by
  induction d generalizing z p with
  | zero =>
    cases p with
    | nil => simp [accept,allPaths,start]
    | cons x xs =>
      rw [accept,allPaths]
      have g : ∀ w, step rank z x ≠ some w := by
        intro w e;have := (decrease h e).2.1;omega
      simp [start,g]
  | succ d ih =>
    rw [allPaths,List.mem_append,List.mem_flatMap]
    cases p with
    | nil => simp [accept,inBlock,start]
    | cons x xs =>
      rw [accept]
      have c : x::xs ∉ start rank z := by unfold start;split <;> simp
      rw [or_iff_right c]
      constructor
      · rintro ⟨i,_,r⟩
        obtain ⟨w,v,e,u,s⟩ := (inBlock _ _ _ _ _).mp r
        cases s
        obtain ⟨b,l,_⟩ := decrease h e
        exact ⟨w,e,(ih w b (by omega) _).mp u⟩
      · rintro ⟨w,e,u⟩
        obtain ⟨b,l,j⟩ := decrease h e
        exact ⟨x,j,(inBlock _ _ _ _ _).mpr ⟨w,xs,e,(ih w b (by omega) _).mpr u,rfl⟩⟩

theorem size (rank : Bool) (n d : Nat) (z : Node) :
    (allPaths rank n d z).length = spec rank n d z := by
  have u (v : Node) : (start rank v).length=(terminal rank v).toNat := by
    unfold start;cases terminal rank v <;> rfl
  induction d generalizing z with
  | zero => exact u _
  | succ d ih =>
    rw [allPaths,List.length_append,u,List.length_flatMap,spec]
    congr 2
    apply List.map_congr_left
    intro x _
    unfold block
    cases step rank z x <;> simp [ih]
#print axioms enumerates
#print axioms distinct
#print axioms size
end OPAC.PartitionDP
