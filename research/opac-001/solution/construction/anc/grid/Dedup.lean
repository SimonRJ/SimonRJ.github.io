import Std
namespace OPAC.Pick
open Std
variable {X A B I : Type}
def unique [DecidableEq X] : List X → List X
| [] => []
| a::l => if a∈l then unique l else a::unique l
@[simp] theorem memUnique [DecidableEq X] (x : X) (l : List X) : x ∈ unique l ↔ x∈l := by
  induction l with
  | nil => simp [unique]
  | cons a l ih => rw [unique];split <;> simp [ih] <;> grind
theorem noRepeat [DecidableEq X] (l : List X) : (unique l).Nodup := by
  induction l with
  | nil => exact .nil
  | cons a l ih => rw [unique];split <;> simp_all
end OPAC.Pick
