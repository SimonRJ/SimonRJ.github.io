import VariationBounds

/-! Explicit interval and E words, including their closing jumps. -/
namespace OPAC.Variation
open OPAC.Steps OPAC.Jumps
variable {p : Int}

def run : Nat → Int → List Int
  | 0,_ => []
  | n+1,j => (j+1)::run n (j+1)

def straight (p j : Int) := j::run (p-1).toNat j
def bent (p j : Int) := j::(j+p+1)::(j+2)::run (p-3).toNat (j+2)

theorem runLen (n : Nat) (j : Int) : (run n j).length=n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp [run,ih]

theorem runMem (n : Nat) (j x : Int) : x∈run n j ↔ j+1≤x ∧ x≤j+n := by
  induction n generalizing j with
  | zero => simp [run];omega
  | succ n ih => simp [run,ih];omega

theorem runJumps (n : Nat) (j b : Int) :
    List.zipWith (fun x y => y-x) (j::run n j) (run n j++[b]) =
    List.replicate n 1 ++ [b-j-n] := by
  induction n generalizing j with
  | zero => simp [run]
  | succ n ih =>
    simp only [run,List.cons_append,List.zipWith_cons_cons,ih,List.replicate_succ]
    rw [show j+1-j=1 by omega,show b-(j+1)-n=b-j-(n.succ:Int) by omega]

theorem straightJumps (hp : 3 ≤ p) (j : Int) :
    cyclic (straight p j)=List.replicate (p-1).toNat 1 ++ [1-p] := by
  have := runJumps (p-1).toNat j j
  rw [show j-j-((p-1).toNat:Int)=1-p by omega] at this
  exact this

theorem bentJumps (hp : 3 ≤ p) (j : Int) :
    cyclic (bent p j)=(p+1)::(1-p)::(List.replicate (p-3).toNat 1 ++ [1-p]) := by
  simp only [cyclic,bent,List.tail_cons,List.take_succ_cons,List.take_zero,
    List.cons_append,List.zipWith_cons_cons,runJumps]
  rw [show j+p+1-j=p+1 by omega,show j+2-(j+p+1)=1-p by omega,
    show j-(j+2)-((p-3).toNat:Int)=1-p by omega]

theorem straightMem (hp : 3 ≤ p) (j x : Int) : x ∈ straight p j ↔ Interval p j x := by
  simp only [straight,List.mem_cons,runMem,Interval];omega

theorem bentMem (hp : 3 ≤ p) (j x : Int) : x ∈ bent p j ↔ Exceptional p j x := by
  simp only [bent,List.mem_cons,runMem,Exceptional];omega

theorem wordMoves (hp : 3 ≤ p) (j : Int) :
    ((straight p j).length:Int)=p ∧ Moves p 1 (cyclic (straight p j)) ∧
    ((bent p j).length:Int)=p ∧ Moves p 1 (cyclic (bent p j)) := by
  rw [straightJumps hp,bentJumps hp]
  simp only [straight,bent,List.length_cons,runLen,Moves,List.mem_cons,
    List.mem_append,List.mem_replicate,List.not_mem_nil,or_false]
  refine ⟨by omega,?_,by omega,?_⟩
  · rintro d (⟨_,rfl⟩|rfl)
    · rfl
    · exact Int.sub_emod_right _ _
  · rintro d (rfl|rfl|⟨_,rfl⟩|rfl)
    · rw [Int.add_comm,Int.add_emod_right]
    · exact Int.sub_emod_right _ _
    · rfl
    · exact Int.sub_emod_right _ _

theorem replicateCost (n : Nat) (xs : List Int) :
    variation (List.replicate n 1 ++ xs) = (n:Int)+variation xs := by
  induction n with
  | zero => simp
  | succ n ih =>
    unfold variation at *
    simp only [List.replicate_succ,List.cons_append,List.map_cons,List.sum_cons,ih]
    omega

theorem wordCost (hp : 3 ≤ p) (j : Int) :
    variation (cyclic (straight p j))=2*(p-1) ∧
    variation (cyclic (bent p j))=4*(p-1) := by
  rw [straightJumps hp,bentJumps hp,replicateCost]
  have cons (d : Int) (ds : List Int) :
      variation (d::ds)=(d.natAbs:Int)+variation ds := by simp [variation]
  simp only [cons,replicateCost]
  have : variation []=0 := rfl
  omega

def Pattern (o : Cycle p) := ∃ j, o.xs=straight p j ∨ o.xs=bent p j

theorem patternSharp (hp : 3 ≤ p) (o : Cycle p) (t : Pattern o) :
    Fits o (p+1) ∧ BoundedBy (p+1) (cyclic o.xs) ∧
    total o=2*(p-1)*(1+exceptional o) := by
  obtain ⟨j,s|s⟩ := t
  · have w : Fits o (p-1) := by
      unfold Fits
      simp only [s,straightMem hp,Interval];omega
    refine ⟨fun x m y n => by have := w x m y n;omega,?_,?_⟩
    · rw [s,straightJumps hp]
      simp only [BoundedBy,List.mem_append,List.mem_replicate,List.mem_singleton]
      intro d b;omega
    · unfold total exceptional
      rw [s,(wordCost hp j).1,ite_eq_left w];omega
  · have w : ¬ Fits o (p-1) := by
      unfold Fits
      rw [s]
      intro a
      have := a j (by simp [bent]) (j+p+1) (by simp [bent])
      omega
    refine ⟨?_,?_,?_⟩
    · unfold Fits
      simp only [s,bentMem hp,Exceptional]
      intro x m y n;omega
    · rw [s,bentJumps hp]
      simp only [BoundedBy,List.mem_cons,List.mem_append,List.mem_replicate,List.not_mem_nil,or_false]
      intro d b;omega
    · unfold total exceptional
      rw [s,(wordCost hp j).2,ite_eq_right w];omega

theorem attain (hp : 3 ≤ p) (os : List (Cycle p)) (t : ∀ o∈os, Pattern o) :
    (∀ o∈os, Fits o (p+1) ∧ BoundedBy (p+1) (cyclic o.xs)) ∧
    count os total=2*(p-1)*((os.length:Int)+count os exceptional) := by
  constructor
  · intro o m
    have w := patternSharp hp o (t o m)
    exact ⟨w.1,w.2.1⟩
  · induction os with
    | nil => simp [count]
    | cons o os ih =>
      have h := (patternSharp hp o (t o (by simp))).2.2
      have g := ih (fun x m => t x (List.mem_cons_of_mem _ m))
      rw [count_cons,count_cons,List.length_cons,Int.natCast_add,Int.natCast_one,h,g]
      grind

#print axioms wordMoves
#print axioms wordCost
#print axioms patternSharp
#print axioms attain
end OPAC.Variation
