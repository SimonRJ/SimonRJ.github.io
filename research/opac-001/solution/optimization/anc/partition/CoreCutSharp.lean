import CoreCutRepair
namespace OPAC.Core.Cut
open List

variable {A F : Type}

theorem permExpand (p : Nat) {l r : List (F × Int)} (v : l.Perm r) :
    (expand p l).Perm (expand p r) := (v.map (interval p)).flatten

theorem sizesAppend {p : Nat} {l r : List (Cycle F)} (h : Sizes p l) (g : Sizes p r) :
    Sizes p (l++r) := by
  intro z m
  exact (List.mem_append.mp m).elim (h z) (g z)

theorem plainRows (k : Nat) (l : List (F × Int)) :
    Sizes (k+3) (l.map (plain k)) ∧ (l.map (plain k)).flatMap sites=expand (k+3) l := by
  constructor
  · intro r h
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    exact plain_size k a
  · induction l with
    | nil => rfl
    | cons z l ih =>
      rw [List.map_cons,List.flatMap_cons,plain_eq,ih];rfl

variable [DecidableEq F]
theorem plainRowsCost (k : Nat) (l : List (F × Int)) :
    total variableRow (l.map (plain k))=0 ∧ total changes (l.map (plain k))=0 := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons z l ih =>
    rw [List.map_cons,total_cons,total_cons,(plain_cost k z).1,(plain_cost k z).2,ih.1,ih.2]
    decide

def other (t : Int) (x : F) (a : F × Int) := a.1!=x && a.2==t

/-- Supply of the two neighbouring starts in X and the middle
starts in its complement, counted with multiplicity. -/
def Supply (t : Int) (x : F) (d : Nat) (l : List (F × Int)) :=
  d ≤ l.count (x,t-1) ∧ d ≤ l.count (x,t+1) ∧ d ≤ (l.filter (other t x)).length

theorem reserve (t : Int) (x : F) {d : Nat} {l : List (F × Int)}
    (h : Supply t x (d+1) l) :
    ∃ (y : F) (r : List (F × Int)), y≠x ∧ l.Perm (triple t x y ++ r) ∧ Supply t x d r := by
  obtain ⟨a,b,c⟩ := h
  have f := List.count_pos_iff.mp (show 0<l.count (x,t-1) by omega)
  have g := List.count_pos_iff.mp (show 0<l.count (x,t+1) by omega)
  obtain ⟨⟨y,s⟩,m⟩ := List.length_pos_iff_exists_mem.mp
    (show 0<(l.filter (other t x)).length by omega)
  simp [other] at m
  obtain ⟨m,e,e0⟩ := m;subst s
  have p := List.perm_cons_erase f
  have p' := p.trans ((List.perm_cons_erase
    ((List.mem_cons.mp (p.mem_iff.mp g)).resolve_left (by simp;omega))).cons _)
  have q := p'.trans (((List.perm_cons_erase
    ((List.mem_cons.mp ((List.mem_cons.mp (p'.mem_iff.mp m)).resolve_left
      (by simp [e]))).resolve_left (by simp [e]))).cons _).cons _)
  refine ⟨y,_,e,q,?_⟩
  rw [q.count_eq] at a b
  rw [(q.filter (other t x)).length_eq] at c
  have g1 : t-1≠t+1 := by omega
  simp [e,g1,Ne.symm g1] at a b
  simp only [List.filter_cons,show other t x (x,t-1)=false by simp [other],
    show other t x (x,t+1)=false by simp [other],show other t x (y,t)=true by simp [other,e],
    Bool.false_eq_true,ite_false,ite_true,List.length_cons] at c
  unfold Supply
  omega

theorem attainable (k : Nat) (t : Int) (x : F) {d : Nat} {l : List (F × Int)}
    (h : Supply t x d l) :
    ∃ rs : List (Cycle F), Sizes (k+3) rs ∧
      Divisible (k+3) (rs.flatMap sites) l (List.replicate d (x,t)) ∧
      total variableRow rs=2*d ∧ total changes rs=4*d := by
  induction d generalizing l with
  | zero =>
    refine ⟨l.map (plain k),(plainRows k l).1,?_,?_⟩
    · rw [Divisible,(plainRows k l).2]
      simp [expand]
    · simpa using plainRowsCost k l
  | succ d ih =>
    obtain ⟨y,r,e,p,g⟩ := reserve t x h
    obtain ⟨rs,s,m,u,v⟩ := ih g
    refine ⟨pair k t x y ++ rs,sizesAppend (pair_size k t x y) s,?_,?_,?_⟩
    · unfold Divisible
      rw [List.flatMap_append,List.replicate_succ,
        show expand (k+3) ((x,t)::List.replicate d (x,t)) =
          interval (k+3) (x,t) ++ expand (k+3) (List.replicate d (x,t)) from List.flatMap_cons]
      apply List.Perm.trans _ (permExpand _ p.symm)
      unfold expand
      rw [List.flatMap_append]
      exact (permuteFour ..).trans ((pair_identity k t x y).append m)
    · rw [total_append,(pair_cost k t x y e).1,u];omega
    · rw [total_append,(pair_cost k t x y e).2,v];omega

/-- Both sharp bounds under the single-negative-entry hypothesis,
with arbitrary period, fibre type and object type. -/
theorem sharp {p : Nat} (t : Int) (x : F) (f : A → F × Int) (objects : List A)
    {d : Nat} {pos : List (F × Int)} (h : 3≤p)
    (v : Divisible p (objects.map f) pos (List.replicate d (x,t)))
    (only : (x,t)∉pos) (g : Supply t x d pos) :
    (∀ rs, Covers f objects p rs →
      2*(d:Int) ≤ total variableRow rs ∧ 4*(d:Int) ≤ total changes rs) ∧
    (∃ rs, Covers f objects p rs ∧ total variableRow rs=2*d ∧ total changes rs=4*d) := by
  have a : coefficient pos (List.replicate d (x,t)) (x,t)=-(d:Int) := by
    rw [coefficient,List.count_eq_zero.mpr only,List.count_replicate]
    simp
  refine ⟨lower t x f objects (by omega) v a,?_⟩
  obtain ⟨k,rfl⟩ : ∃ k : Nat, p=k+3 := ⟨p-3,by omega⟩
  obtain ⟨rs,s,w,u,y⟩ := attainable k t x g
  refine ⟨rs,(cover_iff ..).mpr ⟨s,?_⟩,u,y⟩
  apply List.perm_iff_count.mpr
  intro b
  have e := (List.Perm.trans w (List.Perm.symm v)).count_eq b
  rw [List.count_append,List.count_append] at e
  omega

#print axioms attainable
#print axioms sharp
end OPAC.Core.Cut
