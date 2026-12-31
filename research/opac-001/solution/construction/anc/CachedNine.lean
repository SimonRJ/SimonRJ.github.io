import DirectMain
import DirectNine
namespace OPAC.Port.Direct
open OPAC.Strip OPAC.Port.Audit
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 20000

theorem transport {X : Type} {P Q : X → Prop} {c : X → Int} (e : P=Q) (a : Match P c)
    (w : Match Q c=Match P c) : (Eq.mpr w a).run=a.run := by
  subst Q;rfl

def nine (r : Int) : Net (both false 9 r) (tone false r) (deg false) := by
  refine ⟨at9 r,?_⟩
  intro x v
  have e (y : Label) : pureP false 9 (r+inc false) y ↔ Strip.box (both false 9 r) (deg false) y := by
    rw [(classEq _ _ _ _).1];exact or_and_right.symm
  have u := (labelledMatch false 9 (r+inc false) (by simp [good])).spec x ((e x).mpr v)
  exact ⟨(e _).mp u.1,u.2⟩

theorem finite9 (r : Int) : Small (both false 9 r) := by
  refine ⟨shapes 9,?_⟩
  rintro x (v|v) <;> exact shapesSpec v.1 (Nat.le_of_eq v.2.1)

def g (r : Int) := (raw false 9 (by simp [good]) r).run
theorem eqG (r : Int) : g r=(solve (nine r) (finite9 r) (fun _ v => v) (by decide)).run := by
  have e : pureP false 9 (r+inc false)=Strip.box (both false 9 r) (deg false) := by
    funext x;apply propext;rw [(classEq _ _ _ _).1];exact or_and_right.symm
  let a := labelledMatch false 9 (r+inc false) (by simp [good])
  let m : Net (both false 9 r) (tone false r) (deg false) :=
    Eq.mpr (congrArg (fun p => Match p (fun x : Label => tone false r x.1)) e.symm) a
  have u : m.run=(nine r).run := transport e a _
  have z : m=nine r := by
    generalize m=t at *
    cases t;unfold nine at *;simp_all only
  change (solve m (finite9 r) (fun _ v => v) (by decide)).run=_
  rw [z]

theorem win (r : Int) (x y : Shape)
    (t : hit (nine r) x ∧ out (nine r) x=y) : g r x=y := by
  rw [eqG,solve.eq_1]
  simp only [Strip.combine,t.1,ite_true,t.2]

def cache (l : List (Label × Label)) (x : Label) :=
  match l.find? (fun y => y.1==x) with
  | some z => z.2
  | none => at9 0 x

theorem cacheEq (l : List (Label × Label)) (v : ∀ y∈l, at9 0 y.1=y.2) : cache l = at9 0 := by
  funext x;unfold cache
  split
  · rename_i z e
    have h := List.find?_some e
    have h : z.1=x := eq_of_beq h
    rw [←h];exact (v z (List.mem_of_find?_eq_some e)).symm
  · rfl

theorem backward {x y : Label} (v : Strip.box (both false 9 0) (deg false) x)
    (e : at9 0 x=y) : at9 0 y=x := by
  subst y;exact ((nine 0).spec x v).2.1

def entries : List (Label × Label) := [
(([7, 2], 0),([8, 1], 2)),
(([8, 1], 2),([7, 2], 0)),
(([7, 2], 1),([5, 2, 1, 1], 3)),
(([5, 2, 1, 1], 3),([7, 2], 1)),
(([7, 2], 2),([8, 1], 0)),
(([8, 1], 0),([7, 2], 2)),
(([7, 2], 3),([4, 3, 2], 2)),
(([4, 3, 2], 2),([7, 2], 3)),
(([7, 2], 4),([5, 2, 1, 1], 1)),
(([5, 2, 1, 1], 1),([7, 2], 4)),
(([5, 1, 1, 1, 1], 0),([2, 2, 2, 1, 1, 1], 0)),
(([2, 2, 2, 1, 1, 1], 0),([5, 1, 1, 1, 1], 0)),
(([5, 1, 1, 1, 1], 1),([3, 1, 1, 1, 1, 1, 1], 3)),
(([3, 1, 1, 1, 1, 1, 1], 3),([5, 1, 1, 1, 1], 1)),
(([5, 1, 1, 1, 1], 2),([5, 2, 1, 1], 0)),
(([5, 2, 1, 1], 0),([5, 1, 1, 1, 1], 2)),
(([5, 1, 1, 1, 1], 3),([8, 1], 4)),
(([8, 1], 4),([5, 1, 1, 1, 1], 3)),
(([5, 1, 1, 1, 1], 4),([5, 2, 1, 1], 2)),
(([5, 2, 1, 1], 2),([5, 1, 1, 1, 1], 4)),
(([4, 3, 1, 1], 0),([4, 3, 2], 1)),
(([4, 3, 2], 1),([4, 3, 1, 1], 0)),
(([4, 3, 1, 1], 1),([4, 4, 1], 2)),
(([4, 4, 1], 2),([4, 3, 1, 1], 1)),
(([4, 3, 1, 1], 2),([4, 3, 2], 0)),
(([4, 3, 2], 0),([4, 3, 1, 1], 2)),
(([4, 3, 1, 1], 3),([4, 4, 1], 4)),
(([4, 4, 1], 4),([4, 3, 1, 1], 3)),
(([4, 3, 1, 1], 4),([4, 4, 1], 1)),
(([4, 4, 1], 1),([4, 3, 1, 1], 4)),
(([4, 2, 2, 1], 0),([3, 1, 1, 1, 1, 1, 1], 1)),
(([3, 1, 1, 1, 1, 1, 1], 1),([4, 2, 2, 1], 0)),
(([4, 2, 2, 1], 1),([2, 2, 2, 1, 1, 1], 3)),
(([2, 2, 2, 1, 1, 1], 3),([4, 2, 2, 1], 1)),
(([4, 2, 2, 1], 2),([2, 2, 2, 1, 1, 1], 1)),
(([2, 2, 2, 1, 1, 1], 1),([4, 2, 2, 1], 2)),
(([4, 2, 2, 1], 3),([2, 2, 2, 1, 1, 1], 2)),
(([2, 2, 2, 1, 1, 1], 2),([4, 2, 2, 1], 3)),
(([4, 2, 2, 1], 4),([2, 2, 2, 1, 1, 1], 4)),
(([2, 2, 2, 1, 1, 1], 4),([4, 2, 2, 1], 4)),
(([3, 3, 3], 0),([4, 3, 2], 3)),
(([4, 3, 2], 3),([3, 3, 3], 0)),
(([3, 3, 3], 1),([8, 1], 3)),
(([8, 1], 3),([3, 3, 3], 1)),
(([3, 3, 3], 2),([4, 4, 1], 0)),
(([4, 4, 1], 0),([3, 3, 3], 2)),
(([3, 3, 3], 3),([5, 2, 1, 1], 4)),
(([5, 2, 1, 1], 4),([3, 3, 3], 3)),
(([3, 3, 3], 4),([4, 3, 2], 4)),
(([4, 3, 2], 4),([3, 3, 3], 4)),
(([2, 2, 1, 1, 1, 1, 1], 0),([3, 1, 1, 1, 1, 1, 1], 2)),
(([3, 1, 1, 1, 1, 1, 1], 2),([2, 2, 1, 1, 1, 1, 1], 0)),
(([2, 2, 1, 1, 1, 1, 1], 1),([4, 4, 1], 3)),
(([4, 4, 1], 3),([2, 2, 1, 1, 1, 1, 1], 1)),
(([2, 2, 1, 1, 1, 1, 1], 2),([3, 1, 1, 1, 1, 1, 1], 4)),
(([3, 1, 1, 1, 1, 1, 1], 4),([2, 2, 1, 1, 1, 1, 1], 2)),
(([2, 2, 1, 1, 1, 1, 1], 3),([8, 1], 1)),
(([8, 1], 1),([2, 2, 1, 1, 1, 1, 1], 3)),
(([2, 2, 1, 1, 1, 1, 1], 4),([3, 1, 1, 1, 1, 1, 1], 0)),
(([3, 1, 1, 1, 1, 1, 1], 0),([2, 2, 1, 1, 1, 1, 1], 4))]
theorem agrees : cache entries = at9 0 := by
  apply cacheEq;intro z h
  simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cell0_00
  · exact backward (by decide) cell0_00
  · exact cell0_01
  · exact backward (by decide) cell0_01
  · exact cell0_02
  · exact backward (by decide) cell0_02
  · exact cell0_03
  · exact backward (by decide) cell0_03
  · exact cell0_04
  · exact backward (by decide) cell0_04
  · exact cell0_05
  · exact backward (by decide) cell0_05
  · exact cell0_06
  · exact backward (by decide) cell0_06
  · exact cell0_07
  · exact backward (by decide) cell0_07
  · exact cell0_08
  · exact backward (by decide) cell0_08
  · exact cell0_09
  · exact backward (by decide) cell0_09
  · exact cell0_10
  · exact backward (by decide) cell0_10
  · exact cell0_11
  · exact backward (by decide) cell0_11
  · exact cell0_12
  · exact backward (by decide) cell0_12
  · exact cell0_13
  · exact backward (by decide) cell0_13
  · exact cell0_14
  · exact backward (by decide) cell0_14
  · exact cell0_15
  · exact backward (by decide) cell0_15
  · exact cell0_16
  · exact backward (by decide) cell0_16
  · exact cell0_17
  · exact backward (by decide) cell0_17
  · exact cell0_18
  · exact backward (by decide) cell0_18
  · exact cell0_19
  · exact backward (by decide) cell0_19
  · exact cell0_20
  · exact backward (by decide) cell0_20
  · exact cell0_21
  · exact backward (by decide) cell0_21
  · exact cell0_22
  · exact backward (by decide) cell0_22
  · exact cell0_23
  · exact backward (by decide) cell0_23
  · exact cell0_24
  · exact backward (by decide) cell0_24
  · exact cell0_25
  · exact backward (by decide) cell0_25
  · exact cell0_26
  · exact backward (by decide) cell0_26
  · exact cell0_27
  · exact backward (by decide) cell0_27
  · exact cell0_28
  · exact backward (by decide) cell0_28
  · exact cell0_29
  · exact backward (by decide) cell0_29

def fast : Net (both false 9 0) (tone false 0) (deg false) := by
  refine ⟨cache entries,?_⟩
  rw [agrees];exact (nine 0).spec
theorem fastEq : nine 0=fast := by
  unfold fast nine
  congr 1;exact agrees.symm
def lastSeed : Shape := [2,2,1,1,1,1,1]
def residual := shrink fast (by decide) (finite9 0)
theorem missed : ¬hit fast lastSeed := by decide +kernel
theorem trail : residual.run (lastSeed,0)=([5,2,1,1],0) := by decide +kernel
#print axioms trail
end OPAC.Port.Direct
