import Descent
import Matching
namespace OPAC.Port
def fiber (s : Bool) (n : Nat) (r : Int) (x : Shape) :=
  IsPart x ∧ x.sum=n ∧ rank x%p s=r%p s
abbrev Fiber (s : Bool) (n : Nat) (r : Int) := {x // fiber s n r x}
abbrev Ports (s : Bool) := Fin (deg s)
abbrev Side (s : Bool) (n : Nat) (r : Int) := Fiber s n r × Ports s
def expose {s n r} (x : Side s n r) : Label := (x.1.val,x.2.val)
def onSide (s : Bool) (n : Nat) (r : Int) (x : Label) := fiber s n r x.1 ∧ x.2<deg s
def restore {s n r x} (h : onSide s n r x) : Side s n r := (⟨x.1,h.1⟩,⟨x.2,h.2⟩)
theorem shown {s n r} (x : Side s n r) : onSide s n r (expose x) := ⟨x.1.property,x.2.isLt⟩
theorem faithful {s n r} (x y : Side s n r) (e : expose x=expose y) : x=y :=
  Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Fin.ext (congrArg Prod.snd e))

theorem classEq (s : Bool) (n : Nat) (r : Int) (x : Label) :
    (pureP s n (r+inc s) x ↔ onSide s n r x ∨ onSide s n (r+1) x) ∧
    (onSide s n r x → pureC s (r+inc s) x=0) ∧
    (onSide s n (r+1) x → pureC s (r+inc s) x=1) := by
  cases s <;> simp [pureP,target,inc,p,onSide,fiber,pureC,hue] <;> grind

theorem finiteFiber (s : Bool) (n : Nat) (r : Int) : Small (fiber s n r) :=
  ⟨shapes n,fun _ v => shapesSpec v.1 (Nat.le_of_eq v.2.1)⟩

instance (s : Bool) (n : Nat) (r : Int) (x : Shape) : Decidable (fiber s n r x) := by unfold fiber;infer_instance
def universal (s : Bool) (n : Nat) (r : Int) (h : good s n) :
    Lift (Fiber s n r) (Fiber s n (r+1)) (Ports s) := by
  obtain ⟨f,w⟩ := labelledMatch s n (r+inc s) h
  have next (x : Side s n r) : onSide s n (r+1) (f (expose x)) ∧ f (f (expose x))=expose x := by
    obtain ⟨u,e,c⟩ := w _ ((classEq s n r _).1.mpr (.inl (shown x)))
    refine ⟨((classEq s n r _).1.mp u).resolve_left ?_,e⟩
    intro a
    rw [(classEq s n r _).2.1 a,(classEq s n r _).2.1 (shown x)] at c
    contradiction
  have prev (x : Side s n (r+1)) : onSide s n r (f (expose x)) ∧ f (f (expose x))=expose x := by
    obtain ⟨u,e,c⟩ := w _ ((classEq s n r _).1.mpr (.inr (shown x)))
    refine ⟨((classEq s n r _).1.mp u).resolve_right ?_,e⟩
    intro a
    rw [(classEq s n r _).2.2 a,(classEq s n r _).2.2 (shown x)] at c
    contradiction
  let l := restrictList (fiber s n r) (shapes n)
  have c (x : Fiber s n r) : x∈l := by
    have v := x.property
    exact List.mem_filterMap.mpr ⟨x.val,shapesSpec v.1 (Nat.le_of_eq v.2.1),by simp [v]⟩
  exact ⟨l.flatMap (fun x => (List.finRange (deg s)).map (Prod.mk x)),
    fun (x,i) => List.mem_flatMap.mpr ⟨x,c x,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩⟩,
    fun x => restore (next x).1,fun y => restore (prev y).1,
    fun x => faithful _ _ (next x).2,fun y => faithful _ _ (prev y).2⟩

def fiveLift (k : Nat) (r : Int) :
    Lift (Fiber false (5*k+4) r) (Fiber false (5*k+4) (r+1)) (Fin 5) :=
  universal false _ r (by simp [good])
def sevenLift (k : Nat) (r : Int) :
    Lift (Fiber true (7*k+5) r) (Fiber true (7*k+5) (r+1)) (Fin 14) :=
  universal true _ r (by simp [good])
#print axioms fiveLift
#print axioms sevenLift
end OPAC.Port
