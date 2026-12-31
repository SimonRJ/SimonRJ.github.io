import DissectJacobi
namespace OPAC.Dissect
noncomputable section
open Classical
set_option maxHeartbeats 0
set_option maxRecDepth 50000

variable {X Y : Type}
def finite (w : X → Int) := Small (fun x => w x ≠ 0)

-- Every evaluation below comes with a support proof; the value on
-- infinite support is immaterial.
def evalZ (w : X → Int) :=
  if h : finite w then total (enum h) w else 0

theorem evaluate (w : X → Int) (l : List X) (d : l.Nodup)
    (h : ∀ x, w x≠0 → x ∈ l) : total l w = evalZ w := by
  have fin : finite w := ⟨l,h⟩
  rw [evalZ,dite_eq_left fin]
  rw [dropZero l (fun x => decide (w x ≠ 0)) w (by simp)]
  apply totalPerm
  apply (List.perm_ext_iff_of_nodup (d.filter _) (show (enum fin).Nodup from Pick.noRepeat _)).mpr
  intro x
  simp only [List.mem_filter,decide_eq_true_eq]
  erw [enumMem fin x]
  exact ⟨And.right,fun a => ⟨h x a,a⟩⟩

theorem linear (a b : Int) (f g : X → Int) (l : List X) :
    total l (fun x => a*f x + b*g x) = a*total l f + b*total l g := by
  induction l with
  | nil => simp [total]
  | cons x l ih => simp only [total,List.map_cons,List.sum_cons] at *;grind

def atN (N E wt : Int) := if E=N then wt else 0
