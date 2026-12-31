import CachedNine
namespace OPAC.Port.Direct
open OPAC.Strip OPAC.Port.Audit
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 20000

theorem secondRound {X : Type} [DecidableEq X] {d : Nat} {P : X → Prop} [DecidablePred P]
    {c : X → Int} (a : Net P c d) (f : Small P) (h : 0<d) (x y : X)
    (m : P x) (miss : ¬hit a x) (w : hit (shrink a h f) x ∧ out (shrink a h f) x=y) :
    (solve a f (fun _ v => v) h).run x=y := by
  rw [solve.eq_1]
  simp only [Strip.combine,ite_eq_right miss,dite_eq_left m]
  rw [solve.eq_1]
  change (if hit (shrink a h f) x then out (shrink a h f) x else _) = _
  rw [ite_eq_left w.1,w.2]

theorem fourth : g 0 lastSeed=[5,2,1,1] := by
  rw [eqG,fastEq]
  apply secondRound _ _ _ _ _ (by decide) missed
  decide +kernel

def seed9 : Seed false 9 := ⟨[7,2],by decide⟩
def F9 := fiveCycle 1
def row (i : Nat) := (F9.atR i seed9).val

theorem step (i : Nat) (v : i<5) : turn5 1 (row i)=row ((i+1)%5) := by
  let x := F9.atR i seed9
  have a : turn5 1 x.val=(F9.turn x).val := by
    unfold turn5 action;rw [dite_eq_left x.property];rfl
  change turn5 1 x.val=_
  rw [a]
  unfold x Frame.turn
  rw [F9.index i v,F9.retract i v];rfl

theorem fiveRows (a : g 0 [7,2]=[8,1]) (b : g 1 [8,1]=[6,1,1,1])
    (c : g 1 [5,2,1,1]=[5,3,1]) (d : g 0 lastSeed=[5,2,1,1]) :
    row 0=[7,2] ∧ row 1=[8,1] ∧ row 2=[6,1,1,1] ∧
    row 3=[3,2,2,1,1] ∧ row 4=[4,2,1,1,1] := by
  refine ⟨rfl,a,?_,?_,?_⟩
  · change g 1 (g 0 [7,2])=_
    rw [a,b]
  · change conjugate (g 1 (g 0 lastSeed))=_
    rw [d,c];decide
  · change conjugate (g 0 lastSeed)=_
    rw [d];decide

theorem cycleProof (a : g 0 [7,2]=[8,1]) (b : g 1 [8,1]=[6,1,1,1])
    (c : g 1 [5,2,1,1]=[5,3,1]) :
    turn5 1 [7,2]=[8,1] ∧ turn5 1 [8,1]=[6,1,1,1] ∧
    turn5 1 [6,1,1,1]=[3,2,2,1,1] ∧ turn5 1 [3,2,2,1,1]=[4,2,1,1,1] ∧
    turn5 1 [4,2,1,1,1]=[7,2] := by
  obtain ⟨e,f,h,i,j⟩ := fiveRows a b c fourth
  exact ⟨(congrArg (turn5 1) e.symm).trans ((step 0 (by decide)).trans f),
    (congrArg (turn5 1) f.symm).trans ((step 1 (by decide)).trans h),
    (congrArg (turn5 1) h.symm).trans ((step 2 (by decide)).trans i),
    (congrArg (turn5 1) i.symm).trans ((step 3 (by decide)).trans j),
    (congrArg (turn5 1) j.symm).trans ((step 4 (by decide)).trans e)⟩
#print axioms cycleProof
end OPAC.Port.Direct
