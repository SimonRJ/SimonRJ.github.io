import LocalScan
import Main
namespace OPAC.Local
open Pick Std
variable {X A B I : Type} [DecidableEq X]

theorem sortedRestrict (key : X → List Int) (inj : ∀ x y, key x=key y → x=y)
    (l r : List X) (c : X → Bool) (m : ∀ x, x∈r ↔ x∈l ∧ c x=true) :
    sortBy key r=(sortBy key l).filter c := by
  let le := fun x y => (compare (key x) (key y)).isLE
  have pw := List.pairwise_mergeSort (le:=le) (fun _ _ _ => TransOrd.isLE_trans)
    (by intro x y;unfold le;rw [OrientedOrd.eq_swap (a:=key x) (b:=key y)]
        cases compare (key y) (key x) <;> rfl)
  have nd (w : List X) : (sortBy key w).Nodup :=
    (List.mergeSort_perm _ le).symm.nodup (noRepeat _)
  have z : (sortBy key r).Perm ((sortBy key l).filter c) := by
    apply (List.perm_ext_iff_of_nodup (nd _) (List.Pairwise.filter _ (nd _))).mpr
    intro x
    unfold sortBy
    rw [List.mem_filter,(List.mergeSort_perm _ _).mem_iff,
      (List.mergeSort_perm _ _).mem_iff,memUnique,memUnique] <;> exact m x
  apply List.Perm.eq_of_pairwise _ (pw _) (List.Pairwise.filter _ (pw _)) z
  intro x y _ _ a b
  apply inj;apply LawfulEqOrd.compare_eq_iff_eq.mp
  unfold le at a b
  rw [OrientedOrd.eq_swap (a:=key y) (b:=key x)] at b
  cases e : compare (key x) (key y) <;> simp [e] at *

variable [DecidableEq A] [DecidableEq B] (q : Query A B I) {L : Lift A B I}
@[inline] def localEdges (v : Correct q L) (key : A × B → List Int) (z : A × B)
    (g : L.edge z.1 z.2) := selected (sortBy key (component q v z g).val)

theorem edgesSpec (v : Correct q L) (i : I)
    (key : A × B → List Int) (inj : ∀ x y, key x=key y → x=y)
    (z : A × B) (g : L.edge z.1 z.2) (x : A × B) :
    x∈localEdges q v key z g ↔ x∈selected (graph L key) ∧ Reach L z x := by
  let d := component q v z g
  let c := has d.val
  have r (x : A × B) : c x=true ↔ Reach L z x := (hasEq _ _).trans (d.property x)
  have sub (y : A × B) (u : Reach L z y) : L.edge y.1 y.2 := by
    cases u with
    | first => exact g
    | step _ e _ => exact e
  have p : Closed (graph L key) c := by
    intro a b w t h
    apply Bool.eq_iff_iff.mpr
    rw [r,r]
    exact ⟨fun s => .step s ((memGraph _ _ _ _).mp t) h,
      fun s => .step s ((memGraph _ _ _ _).mp b) (by unfold incident;grind)⟩
  have e : sortBy key d.val=(graph L key).filter c := by
    apply sortedRestrict key inj
    intro y
    rw [d.property,r,List.mem_map]
    constructor
    · intro w; obtain ⟨j,m⟩ := sub y w
      exact ⟨⟨(y.1,j),L.full _,Prod.ext rfl m⟩,w⟩
    · exact fun w => w.2
  have nd : (graph L key).Nodup := (List.mergeSort_perm _ _).symm.nodup (noRepeat _)
  obtain ⟨a,b⟩ := passes L i key
  have f := feasibleOfTest _ _ a b
  change x∈selected (sortBy key d.val) ↔ _
  rw [e]
  constructor
  · intro u
    have qx := (restrict f p).chosen.sub x ((hasEq _ _).mpr u)
    exact ⟨(locality f p nd x qx).mp u,(r x).mp (List.mem_filter.mp qx).2⟩
  · rintro ⟨u,t⟩
    exact (locality f p nd x (List.mem_filter.mpr ⟨a u,(r _).mpr t⟩)).mpr u


@[inline] def fromLeft (v : Correct q L) (i : I) (key : A × B → List Int)
    (inj : ∀ x y, key x=key y → x=y) (a : A) :
    {b : B // b=(total L i key).val.go a} := by
  let z := (a,(q.f (a,i)).1)
  have e : L.edge z.1 z.2 := ⟨i,by simp [z,v.f]⟩
  let l := localEdges q v key z e
  have w (x) : x∈l ↔ x∈selected (graph L key) ∧ Reach L z x := edgesSpec q v i key inj z e x
  have found : ∃ x∈l, a=x.1 := by
    let b := (total L i key).val.go a
    exact ⟨(a,b),(w _).mpr ⟨(total L i key).property a,
      .step .first (supported L i key a) (.inl rfl)⟩,rfl⟩
  let r := retrieve l Prod.fst Prod.snd a found
  refine ⟨r.val,?_⟩
  obtain ⟨x,m,u,t⟩ := r.property
  have h := (passes L i key).2
  simp only [test,Bool.and_eq_true,List.all_eq_true,agrees,decide_eq_true_eq] at h
  exact t.trans ((h.2 _ ((w _).mp m).1 _ ((total L i key).property a)).mp u.symm)

@[inline] def fromRight (v : Correct q L) (i : I) (key : A × B → List Int)
    (inj : ∀ x y, key x=key y → x=y) (b : B) :
    {a : A // a=(total L i key).val.undo b} := by
  let z := ((q.g (b,i)).1,b)
  have e : L.edge z.1 z.2 := by
    unfold z
    rw [v.g]
    exact ⟨(L.g (b,i)).2,congrArg Prod.fst (L.right (b,i))⟩
  let l := localEdges q v key z e
  have w (x) : x∈l ↔ x∈selected (graph L key) ∧ Reach L z x := edgesSpec q v i key inj z e x
  let a := (total L i key).val.undo b
  have ab : (a,b)∈selected (graph L key) := by
    have m := (total L i key).property a
    rw [show (total L i key).val.go a=b from (total L i key).val.right b] at m
    exact m
  have found : ∃ x∈l, b=x.2 := by
    have s := (passes L i key).1 ab
    exact ⟨(a,b),(w _).mpr ⟨ab,.step .first ((memGraph _ _ _ _).mp s) (.inr rfl)⟩,rfl⟩
  let r := retrieve l Prod.snd Prod.fst b found
  refine ⟨r.val,?_⟩
  obtain ⟨x,m,u,t⟩ := r.property
  have h := (passes L i key).2
  simp only [test,Bool.and_eq_true,List.all_eq_true,agrees,decide_eq_true_eq] at h
  exact t.trans ((h.2 _ ((w _).mp m).1 _ ab).mpr u.symm)

end OPAC.Local

namespace OPAC.Port
open Local
variable {s : Bool} {n : Nat} {r : Int} (h : good s n)

/-- The query object contains only the pointwise labelled maps and the list of labels.
It uses no global enumeration of partitions. -/
def queries (s : Bool) (n : Nat) (r : Int) (h : good s n) :
    Query (Fiber s n r) (Fiber s n (r+1)) (Ports s) :=
  ⟨fun x => restore ((pointLaws s n r h).2.2.1 _ (shown x)).1,
   fun y => restore ((pointLaws s n r h).2.2.2 _ (shown y)).1,
   List.finRange (deg s)⟩

theorem queriesCorrect (s : Bool) (n : Nat) (r : Int) (h : good s n) :
    Correct (queries s n r h) (universal s n r h) :=
  ⟨by funext x; exact faithful _ _ ((pointLaws s n r h).1 x),
   by funext y; exact faithful _ _ ((pointLaws s n r h).2.1 y),
   List.mem_finRange⟩

def localGo (a : Fiber s n r) :=
  (fromLeft (queries s n r h) (queriesCorrect s n r h) (zero s) priority priorityInj a).val

def localUndo (r : Int) (b : Fiber s n (r+1)) :=
  (fromRight (queries s n r h) (queriesCorrect s n r h) (zero s) priority priorityInj b).val

theorem componentLaw (r : Int) :
    localGo (r:=r) h=(adj s n h r).go ∧ localUndo h r=(adj s n h r).undo :=
  ⟨funext fun a => (fromLeft (queries s n r h) (queriesCorrect s n r h) (zero s)
       priority priorityInj a).property,
   funext fun b => (fromRight (queries s n r h) (queriesCorrect s n r h) (zero s)
       priority priorityInj b).property⟩

#print axioms Local.edgesSpec
#print axioms componentLaw
end OPAC.Port
