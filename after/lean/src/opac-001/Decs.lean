import Network
import Cover
namespace OPAC
instance decValid (n : Nat) (x : Shape) : Decidable (Valid n x) := by
  cases x with
  | nil => simp [Valid];infer_instance
  | cons a x =>
    have := decValid a x
    simp only [Valid];infer_instance
termination_by structural x
instance (x : Shape) : Decidable (IsPart x) := by unfold IsPart;infer_instance
instance (a b : Int) : Decidable (Tiles.cone a b) := by unfold Tiles.cone;infer_instance
instance (u : Tiles.Tag) (a b : Int) (d : Bool) : Decidable (Tiles.legal u a b d) := by
  unfold Tiles.legal;infer_instance
instance (k : Int) (d : Bool) : Decidable (Network.copies k d) := by unfold Network.copies;infer_instance
instance (k i : Int) (x : Network.Node) : Decidable (Network.valid k i x) := by
  cases x <;> simp only [Network.valid] <;> infer_instance
structure Ways (A B : Type) where
  mp : A → B
  mpr : B → A
infix:25 " ⇄ " => Ways
def Ways.trans {A B C : Type} (g : A ⇄ B) (h : B ⇄ C) : A ⇄ C :=
  ⟨h.mp ∘ g.mp,g.mpr ∘ h.mpr⟩
def Ways.symm {A B : Type} (g : A ⇄ B) : B ⇄ A := ⟨g.mpr,g.mp⟩
end OPAC
