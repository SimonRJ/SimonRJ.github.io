import HybridRun
import TraceMap
/-! A table that agrees with the signed wires may replace the signed walk inside the hybrid step. -/
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
/-- The table answer when the traced query finishes, and the signed walk otherwise. -/
def tableMove (s : Bool) (n : Nat) (h : good s n) (t : Table) (j : Nat) (x : Shape) : Shape :=
  let a := cls s n j
  let b := cls s n (j+1)
  let front := a.contains x
  let q := (query t j (!front) ((if front then a else b).idxOf x) 6).1
  if q.ok then ((if front then b else a)[q.out]?).getD [] else (Direct.raw s n h j).run x
theorem tableTransfers {s : Bool} {n : Nat} {h : good s n} {t : Table} (g : Agrees s n h t) :
    Hybrid.Run.Transfers s n h (tableMove s n h t) := by
  intro j b x m
  unfold tableMove
  by_cases f : x ∈ cls s n j
  · have c : (cls s n j).contains x=true := by simpa using f
    simp only [c,Bool.not_true,ite_true]
    split
    · rename_i ok
      have q := forwardMap g b (atIndex f) ok
      unfold At at q
      rw [q];rfl
    · rfl
  · have c : (cls s n j).contains x=false := by simpa using f
    simp only [c,Bool.not_false,Bool.false_eq_true,ite_false]
    have y : x ∈ cls s n (j+1) := by
      rcases m with m|m
      · exact absurd ((memCls s n j (by omega) x).mpr m) f
      · exact (memCls s n (j+1) b x).mpr m
    split
    · rename_i ok
      have q := backwardMap g b (atIndex y) ok
      unfold At at q
      rw [q];rfl
    · rfl
#print axioms tableTransfers
end Logged
