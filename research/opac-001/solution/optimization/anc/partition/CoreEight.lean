import CoreRunners
namespace OPAC.Core
open List

def emptyQ : Runners := List.replicate 10 []
def boxQ (i : Fin 10) := emptyQ.set i.val [1]
def fixed (i : Fin 10) (q : Runners) := q.eraseIdx i.val

theorem boxGood (i : Fin 10) :
    Good (boxQ i) ∧ weight (boxQ i)=1 ∧ emptyQ≠boxQ i := by
  have g : ∀ i : Fin 10, ∀ s ∈ boxQ i, s=[] ∨ s=[1] := by
    intro i
    obtain ⟨i,h⟩ := i
    have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [boxQ,emptyQ,List.replicate_succ]
  constructor
  · intro s m
    rcases g i s m with rfl|rfl <;> simp [IsPart,Valid,width]
  · exact (show ∀ j : Fin 10, weight (boxQ j) = 1 ∧ emptyQ≠boxQ j by decide +kernel) i

theorem emptyLabel : (emptyQ,34) ∈ labels 34 := by
  apply (labels_iff ..).mpr
  exact ⟨rfl,by simp [emptyQ,Good,IsPart,Valid],rfl⟩

theorem boxLabel (i : Fin 10) : (boxQ i,24) ∈ labels 34 := by
  apply (labels_iff ..).mpr
  exact ⟨by simp [boxQ,emptyQ],(boxGood i).1,by rw [(boxGood i).2.1]⟩

theorem emptyWeight (q : Runners) (g : Good q) (w : weight q=0) :
    q=List.replicate q.length [] := by
  induction q with
  | nil => rfl
  | cons a l ih =>
    change a.sum + weight l = 0 at w
    have u : a=[] := by
      have := g a (by simp)
      cases a with
      | nil => rfl
      | cons x xs =>
        simp only [IsPart,Valid] at this
        rw [List.sum_cons] at w
        omega
    have e := ih (fun s m => g s (by simp [m])) (by omega)
    rw [List.length_cons,List.replicate_succ,←e,u]

theorem sizesLow (n : Nat) (h : n∈lowSizes) (z : Runners × Nat)
    (m : z∈labels n) : z.2 ∈ lowSizes := by
  have w := ((labels_iff n z.1 z.2).mp m).2.2
  simp [lowSizes] at *
  omega

theorem restLow (z : Runners × Nat) (m : z ∈ labels 34) (e : z.1 ≠ emptyQ) :
    z.2∈lowSizes := by
  obtain ⟨len,g,w⟩ := (labels_iff 34 z.1 z.2).mp m
  have u : weight z.1≠0 := by
    intro h
    apply e
    rw [emptyWeight z.1 g h,len]
    rfl
  simp [lowSizes]
  omega

theorem prepare {F : Type} [DecidableEq F] (l : List (F × Nat)) (d : (l.map Prod.fst).Nodup)
    (x y : F) (a : (x,34) ∈ l) (b : (y,24) ∈ l) :
    ∃ r : List (F × Nat), l.Perm ((x,34)::(y,24)::r) ∧
      ∀ z ∈ r, z.1≠x ∧ z∈l := by
  have p := List.perm_cons_erase a
  have m := p.mem_iff.mp b
  rw [List.mem_cons] at m
  have q := p.trans ((List.perm_cons_erase (m.resolve_left (by simp))).cons _)
  have n := (q.map Prod.fst).nodup d
  refine ⟨_,q,?_⟩
  intro z k
  constructor
  · intro e
    apply (List.nodup_cons.mp n).1
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨z,k,e⟩)
  · exact q.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ k))

theorem perm_family {F : Type} {l r : List (F × Nat)} (h : l.Perm r) :
    (family l).Perm (family r) := (h.map (fun z : F × Nat => (cores z.2).map (Prod.mk z.1))).flatten

/-- Unconditional minima in the ten-runner core/quotient model.
For every choice of the one free runner i, its complement is fixed. -/
theorem eight (i : Fin 10) :
    (∀ rs, Realised observe (objects 34) rs →
      8 ≤ total mixed rs ∧ 16 ≤ total moves rs) ∧
    (∃ rs, Realised observe (objects 34) rs ∧
      total mixed rs=8 ∧ total moves rs=16 ∧ ∀ r ∈ rs, kept (fixed i) r) := by
  obtain ⟨l,p,e⟩ := prepare _ (labels_unique 34) _ _ emptyLabel (boxLabel i)
  exact transfer emptyQ (boxQ i) (boxGood i).2.2 l
    (fun z m => ⟨(e z m).1,restLow z (e z m).2 (e z m).1⟩)
    (fixed i) List.eraseIdx_set_eq.symm observe _ ((perm_family p).map observe)

theorem smaller (n : Nat) (h : n∈lowSizes) :
    ∃ rs, Realised observe (objects n) rs ∧
      total mixed rs=0 ∧ total moves rs=0 ∧ ∀ r ∈ rs, kept id r :=
  smallOnPairs _ (sizesLow n h)

#print axioms eight
#print axioms smaller
end OPAC.Core
