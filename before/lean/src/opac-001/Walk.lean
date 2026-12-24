import Splice
namespace OPAC
variable {X : Type}
def Follows (a b : X → X) (y x : X) := b (a x)≠a x ∧ y=b (a x)
abbrev Ready (a b : X → X) := {x // Acc (Follows a b) x}
def priorStep (a b : X → X) (y x : Ready a b) := Follows a b y.val x.val
theorem readyWF (a b : X → X) : WellFounded (priorStep a b) := by
  constructor
  rintro ⟨x,v⟩
  induction v with
  | intro x _ ih =>
    constructor
    rintro ⟨y,h⟩ z
    exact ih y z
local instance (a b : X → X) : WellFoundedRelation (Ready a b) := ⟨priorStep a b,readyWF a b⟩
def execute [DecidableEq X] (a b : X → X) (x : Ready a b) : X :=
  if e : b (a x.val)=a x.val then a x.val else
    execute a b ⟨b (a x.val),x.property.inv ⟨e,rfl⟩⟩
termination_by x
decreasing_by exact ⟨e,rfl⟩

/-- The fast path and unbounded well-founded continuation agree at every fuel.
The first path also reduces definitionally in the kernel. -/
def prefixWalk [DecidableEq X] (a b : X → X) : Nat → Ready a b → X
| 0, x => execute a b x
| k+1, x => if e : b (a x.val)=a x.val then a x.val else
    prefixWalk a b k ⟨b (a x.val),x.property.inv ⟨e,rfl⟩⟩

theorem prefixSpec [DecidableEq X] (a b : X → X) (k : Nat) (x : Ready a b) :
    prefixWalk a b k x = execute a b x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [prefixWalk,execute]
    split
    · rfl
    · exact ih _

def follow [DecidableEq X] (a b : X → X) (x : X) (h : Acc (Follows a b) x) : X :=
  prefixWalk a b 1024 ⟨x,h⟩
theorem recursion [DecidableEq X] (a b : X → X) (x : X) (h : Acc (Follows a b) x) :
    follow a b x h = if e : b (a x)=a x then a x else follow a b (b (a x)) (h.inv ⟨e,rfl⟩) := by
  unfold follow;simp only [prefixSpec];rw [execute]
namespace Splice
variable {P : X → Prop} {a b : X → X} {s : Splice {x // P x}}
theorem reaches {x y} (w : s.Path x y)
    (ha : ∀ z, (s.a z).val=a z.val) (hb : ∀ z, (s.b z).val=b z.val) :
    Acc (Follows a b) x.val := by
  induction w with
  | last x h =>
    constructor
    intro z v
    have e := congrArg Subtype.val h
    rw [hb,ha] at e
    exact (v.1 e).elim
  | step x y h _ ih =>
    constructor
    intro z v
    rw [hb,ha] at ih
    rw [v.2];exact ih

theorem followSpec [DecidableEq X] {x y} (w : s.Path x y)
    (ha : ∀ z, (s.a z).val=a z.val) (hb : ∀ z, (s.b z).val=b z.val)
    (h : Acc (Follows a b) x.val) : follow a b x.val h=y.val := by
  induction w with
  | last x e =>
    have u := congrArg Subtype.val e
    rw [hb,ha] at u
    rw [recursion,dite_eq_left u,ha]
  | step x y e _ ih =>
    have ne : b (a x.val)≠a x.val := by
      intro t;apply e;apply Subtype.ext;rw [hb,ha,t]
    rw [recursion,dite_eq_right ne]
    have eq : (s.b (s.a x)).val=b (a x.val) := by rw [hb,ha]
    exact (show ∀ z, z=b (a x.val) → ∀ w : Acc (Follows a b) z, follow a b z w=y.val from
      by intro z t;rw [←eq] at t;subst z;exact ih) _ rfl _
end Splice
end OPAC
