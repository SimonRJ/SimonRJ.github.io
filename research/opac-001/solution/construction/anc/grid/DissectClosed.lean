import DissectCancel
namespace OPAC.Dissect
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem zero5 (N : Int) (i : Fin 5) (hn : 0≤N) (hv : N%5=3) :
    ordinaryRank 5 i.val N=0 := by
  apply dropZeroChannel 5 1 3 _ N (by decide) _ hn hv
  intro n _ e
  have t := equation5 0 n i
  simp [sigma,Lattice.T] at t
  rw [vanishing5 _ (by omega)] at t
  omega

theorem zero7 (N : Int) (i : Fin 7) (hn : 0≤N) (hv : N%7=3) :
    ordinaryRank 7 i.val N=0 := by
  apply dropZeroChannel 7 1 3 _ N (by decide) _ hn hv
  intro n _ e
  have t := equation7 0 n i
  simp [sigma,Lattice.T] at t
  rw [vanishing7 _ (by omega)] at t
  omega

#print axioms zero5
#print axioms zero7
