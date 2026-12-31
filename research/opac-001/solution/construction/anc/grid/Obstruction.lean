import GridState
import Decs
namespace OPAC.Grid.Obstruction

/- If the raw transports between different residues matched keys, with
   keys depending on a diagram's own residue and its role as source or
   target only, every alternating triangle would finish at the same
   target as the reverse triangle. We require only injectivity of the
   target keys within their classes. -/

def member (p n : Nat) (r : Int) (x : Shape) :=
  0≤r ∧ r<p ∧ IsPart x ∧ x.sum=n ∧ rank x%p=r
instance (p n : Nat) (r : Int) (x : Shape) : Decidable (member p n r x) := by
  unfold member; infer_instance

universe u
variable {α : Type u} {p n : Nat} {F : Int → Int → Shape → Shape}
  {S T : Int → Shape → α} {a b c : Int} {x y z w w' : Shape}

def separate (p n : Nat) (F : Int → Int → Shape → Shape) (S T : Int → Shape → α) :=
  (∀ a x y, member p n a x → member p n a y → T a x=T a y → x=y) ∧
  ∀ a b x, a≠b → member p n a x → member p n b (F a b x) → S a x=T b (F a b x)

def tri (p n : Nat) (F : Int → Int → Shape → Shape) (a b c : Int) (x y z w : Shape) :=
  a≠b ∧ c≠b ∧ c≠a ∧ member p n a x ∧ member p n b y ∧ member p n c z ∧
  member p n a w ∧ F a b x=y ∧ F c b z=y ∧ F c a z=w
instance (p n : Nat) (F : Int → Int → Shape → Shape) (a b c : Int) (x y z w : Shape) :
    Decidable (tri p n F a b c x y z w) := by
  unfold tri; infer_instance

theorem triangle (s : separate p n F S T) (h : tri p n F a b c x y z w) :
    S a x=T a w ∧ member p n a w := by
  obtain ⟨ab,cb,ca,X,Y,Z,W,e,f,g⟩ := h
  have U := s.2 a b x ab X (by rwa [e])
  have V := s.2 c b z cb Z (by rwa [f])
  have D := s.2 c a z ca Z (by rwa [g])
  rw [e] at U
  rw [f] at V
  rw [g] at D
  exact ⟨U.trans (V.symm.trans D),W⟩

theorem criterion {y' z' : Shape} (h : tri p n F a b c x y z w)
    (k : tri p n F a c b x y' z' w') (d : w≠w') (S T : Int → Shape → α) :
    ¬separate p n F S T := by
  intro s
  obtain ⟨j,U⟩ := triangle s h
  obtain ⟨l,V⟩ := triangle s k
  exact d (s.1 _ _ _ U V (j.symm.trans l))

#print axioms criterion
end OPAC.Grid.Obstruction
