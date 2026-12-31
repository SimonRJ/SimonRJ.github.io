import VariationSquare
import TailThird

/-! The rank difference is the sum over the Durfee squares, using the
literal ordinary rank histogram and the recurrence-defined DZ. -/
namespace OPAC.Durfee
noncomputable section
open Dissect Port
open Classical

def mark (m : Nat) (i : Int) : Int := if i=m then 1 else 0

theorem singleSquare (d N m : Nat) :
    vectorCount d d m (N-↑(d*d:Nat):Int) =
    total (parts N) (fun x => if (encode x).1.length=d then mark m (rank x) else 0) := by
  have h := congrFun (fixedSquare d (mark m)) (2*(N:Int))
  refine Eq.trans ?_ (Eq.trans h.symm ?_)
  · unfold seriesAt gen vectorCount
    apply extEval
    intro x
    unfold hw mark atN
    simp only [Int.natCast_add]
    grind
  · unfold gen
    rw [←evaluate _ (parts N) (Tail.ndParts N)]
    · apply totalBy
      intro x u
      obtain ⟨v,e⟩ := (partsEq N x).mp u
      simp [v,e,atN]
    · intro x e
      rw [partsEq]
      unfold atN at e
      split at e
      · rename_i h
        refine ⟨h.1,?_⟩
        split at e <;> grind
      · contradiction

theorem histRank (N m : Nat) :
    Tail.ordinary N m=total (parts N) (fun x => mark m (rank x)) := by
  unfold Tail.ordinary Tail.rankRows
  induction parts N with
  | nil => rfl
  | cons x l ih =>
    by_cases u : rank x=m <;>
      simp [u,mark,total,Int.add_comm] at ih ⊢ <;> omega

theorem squareInside (N : Nat) (x : Shape) (h : x∈parts N) :
    (encode x).1.length∈List.range (N+1) := by
  obtain ⟨v,e⟩ := (partsEq N x).mp h
  obtain ⟨g,t⟩ := forward x v
  have q := (stats _ g).2.1
  rw [t,e,size] at q
  rw [List.mem_range]
  have bound (d : Nat) : d≤d*d := by
    cases d with
    | zero => exact Nat.zero_le _
    | succ d => rw [Nat.succ_mul];omega
  have := bound (encode x).1.length
  omega

theorem rankSum (N m : Nat) :
    Tail.ordinary N m=total (List.range (N+1)) (fun d => vectorCount d d m (N-↑(d*d:Nat):Int)) := by
  rw [histRank,totalBy (List.range (N+1)) (fun d _ => singleSquare d N m),swapTotal]
  apply totalBy
  intro x h
  symm
  rw [totalBy _ (g:=fun d => if d=(encode x).1.length then mark m (rank x) else 0)
    (by intro d _;simp [eq_comm])]
  exact oneTotal _ _ (squareInside N x h) List.nodup_range (fun _ => mark m (rank x))

def rankTerm (N m d : Nat) := DZ d m (N-↑(d*d:Nat):Int)

theorem rankDifference (N m : Nat) :
    Tail.ordinary N m-Tail.ordinary N (m+1)=total (List.range (N+1)) (rankTerm N m) := by
  rw [rankSum,rankSum,totalSub]
  apply totalBy
  intro d _
  unfold rankTerm
  rw [←deltaSpec,Int.natCast_add,Int.natCast_one]
  rfl

#print axioms rankDifference
end
end OPAC.Durfee
