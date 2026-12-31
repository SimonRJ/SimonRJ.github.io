import Execute
import Safety
namespace OPAC.Engine
open PartitionDP

def balanced (r : Bool) (n h : Nat) (l : List Block) :=
  closed l ∧ ∀ k : Key, legalKey k → volume h k l=(fibre r n k.w k.mode).length

theorem readLegal (r : Bool) (n : Nat) (x : Shape) (t : Table) :
    legalKey (readInput r n x t).1.key := by
  unfold readInput
  dsimp only
  cases raw r n x with
  | nil => simp [orientPath,legalKey]
  | cons a p =>
    cases a
    simp only [orientPath,legalKey,decide_eq_true_eq]
    intro h;rw [h.1];rfl

theorem complete (r f : Bool) (h : Nat) (hp : 0<h) (x : Shape) (v : IsPart x)
    (big : 2≤x.sum)
    (bal : balanced r x.sum h (deck (preload r x.sum).1 x.sum h).1) :
    ∃ y : Shape, (execute r f h x).1=some y ∧ IsPart y ∧ y.sum=x.sum ∧
      (execute r f h x).2≤total x.sum := by
  let n := x.sum
  let l := (deck (preload r n).1 n h).1
  let t := (build r n n).1
  let i := (readInput r n x t).1
  have k := (readBound r n x v rfl big).1
  have a : i.idx<volume h i.key l := by rw [bal.2 _ (readLegal r n x t)];exact k
  obtain ⟨z,e,u,p⟩ := safeMove h hp l bal.1 f i a
  rw [bal.2 z.key u] at p
  have d := (writeBound r n big z).2.2.mpr p
  have j : (execute r f h x).1≠none := by
    change (finish r n t (move h l f i).1).1≠none
    rw [e];exact d
  obtain ⟨g,c⟩ := endToEnd r f h x v big
  cases w : (execute r f h x).1 with
  | none => exact False.elim (j w)
  | some y =>
    have q := g y w
    exact ⟨y,rfl,q.1,q.2,c⟩
#print axioms complete
end OPAC.Engine
