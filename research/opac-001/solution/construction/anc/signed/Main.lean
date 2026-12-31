import Cycles
namespace OPAC.Port
-- This interface for a single labelled input never constructs a list of its rank class.
def point (s : Bool) (n : Nat) (r : Int) (h : good s n) (x : Label) : Label :=
  (labelledMatch s n (r+inc s) h).run x

theorem pointLaws (s : Bool) (n : Nat) (r : Int) (h : good s n) :
    (∀ x : Side s n r, point s n r h (expose x)=expose ((universal s n r h).f x)) ∧
    (∀ y : Side s n (r+1), point s n r h (expose y)=expose ((universal s n r h).g y)) ∧
    (∀ x, onSide s n r x → onSide s n (r+1) (point s n r h x) ∧
        point s n r h (point s n r h x)=x) ∧
    (∀ y, onSide s n (r+1) y → onSide s n r (point s n r h y) ∧
        point s n r h (point s n r h y)=y) := by
  refine ⟨fun _ => rfl,fun _ => rfl,?_,?_⟩
  · intro x v
    let L := universal s n r h
    exact ⟨shown (L.f (restore v)),congrArg expose (L.left (restore v))⟩
  · intro y v
    let L := universal s n r h
    exact ⟨shown (L.g (restore v)),congrArg expose (L.right (restore v))⟩

theorem partsEq (n : Nat) (x : Shape) : x∈parts n ↔ IsPart x ∧ x.sum=n := by
  unfold parts
  rw [spec _ _ _ _ (by omega)]
  exact ⟨fun h => ⟨(cap h.1).1,h.2⟩,fun h => ⟨mono h.1 (Nat.le_trans (widthSum x) (Nat.le_of_eq h.2)),h.2⟩⟩

def iterate (f : Shape → Shape) (x : Shape) : Nat → Shape
| 0 => x
| k+1 => f (iterate f x k)

def action (s : Bool) (n : Nat) (h : good s n) (x : Shape) :=
  if g : IsPart x ∧ x.sum=n then ((system s n h).turn ⟨x,g⟩).val else x

def Statement (p n : Nat) (f : Shape → Shape) :=
  ∀ x ∈ parts n,
    f x ∈ parts n ∧
    (∀ k : Nat, rankMod p (iterate f x k)=(rankMod p x+k)%p) ∧
    iterate f x p=x ∧ (∀ k, 0<k → k<p → iterate f x k≠x) ∧
    f (iterate f x (p-1))=x ∧ iterate f (f x) (p-1)=x ∧
    f (conjugate (f x))=conjugate x

theorem complete (s : Bool) (n : Nat) (h : good s n) :
    Statement (modN s) n (action s n h) := by
  let F := system s n h
  have one (x : Part n) : action s n h x.val=(F.turn x).val := by
    unfold action;rw [dite_eq_left x.property]
  have run (x : Part n) (k : Nat) : iterate (action s n h) x.val k=(F.run x k).val := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate,ih,one];rfl
  intro l g
  let x : Part n := ⟨l,(partsEq n l).mp g⟩
  obtain ⟨⟨e,u⟩,r,⟨v,w⟩,j⟩ := allCycles s n h x
  change action s n h x.val∈parts n ∧ _
  refine ⟨by rw [one];exact (partsEq _ _).mpr (F.turn x).property,?_,?_,?_,?_,?_,?_⟩
  · intro k;rw [show l=x.val from rfl,run];exact r k
  · exact (run x _).trans (congrArg Subtype.val e)
  · intro k a b t
    exact u k a b (Subtype.ext ((run x k).symm.trans t))
  · rw [show l=x.val from rfl,run,one];exact congrArg Subtype.val v
  · rw [show l=x.val from rfl,one,run];exact congrArg Subtype.val w
  · rw [show l=x.val from rfl,one]
    exact (one (transpose (F.turn x))).trans (congrArg Subtype.val j)

def turn5 (k : Nat) := action false (5*k+4) (by simp [good])
def turn7 (k : Nat) := action true (7*k+5) (by simp [good])
theorem OPAC5 (k : Nat) : Statement 5 (5*k+4) (turn5 k) := complete false _ _
theorem OPAC7 (k : Nat) : Statement 7 (7*k+5) (turn7 k) := complete true _ _
#print axioms pointLaws
#print axioms OPAC5
#print axioms OPAC7
end OPAC.Port
