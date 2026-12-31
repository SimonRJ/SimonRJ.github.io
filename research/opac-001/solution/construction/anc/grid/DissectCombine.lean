import DissectJacobi
namespace OPAC.Dissect
noncomputable section
open Port (G geo geoSmall)
open Slot
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem combineZero (p r N i : Int) :
    coeff (rowsAt N) (simple p r vanishing i) = 0 := by
  unfold coeff
  generalize rowsAt N = l
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons,ih];unfold simple diff selected
    split <;> simp
