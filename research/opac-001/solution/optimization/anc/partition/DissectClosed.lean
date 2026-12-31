import DissectCancel
namespace OPAC.Dissect
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 50000

-- The cyclotomic coordinates of 1, c_r, and d_r*d_s respectively.
def U (p i : Int) := diff (e p 0) i
def C (p r i : Int) := diff (c p r) i
def Z (p r s i : Int) := diff (dd p r s) i

theorem zero5 (N : Int) (i : Fin 5) (hn : 0≤N) (hv : N%5=3) :
    ordinaryRank 5 i.val N=0 := by
  apply dropZeroChannel 5 1 3 _ N (by decide) _ hn hv
  intro n _ e
  have t := equation5 0 n i
  simp [sigma,Lattice.T] at t
  rw [vanishing5 _ (by omega)] at t
  omega

theorem p51 (N : Int) (i : Fin 5) (hn : 0≤N) (hv : N%5=2) :
    ordinaryRank 5 i.val N = U 5 i.val * pureRatio 5 1 (N-2) := by
  apply dropPure 5 1 2 _ N _ 2 (by decide) (by decide) (by decide) _ hn hv
  intro n _ v
  have t := equation5 0 n i
  simp [sigma,Lattice.T] at t
  rw [pureFormula5 _ _ (by omega)] at t
  simp [pure5, U, diff,show n+2-4=n-2 by omega] at t ⊢
  grind

theorem p50 (N : Int) (i : Fin 5) (hn : 0≤N) (hv : N%5=0) :
    ordinaryRank 5 i.val N = U 5 i.val * mixedRatio 5 1 1 2 (N-0)
      + Z 5 2 2 i.val * mockSeries 5 1 true (N-0) := by
  apply dropMixed 5 1 0 _ N _ _ 0 0 1 2 true (by decide) (by decide) (by decide) _ hn hv
  intro n _ v
  have t := equation5 0 n i
  simp [sigma,Lattice.T] at t
  rw [mixedFormula5] at t
  · simp [sigma] at t
    rw [mockPhiConv, productRatio _ _ _ 1 2 (by unfold admissible;decide) (by decide) (by decide)] at t
    simp [U,Z,diff,pure5,twist,rise] at t ⊢
    grind
  · simp;omega

theorem p52 (N : Int) (i : Fin 5) (hn : 0≤N) (hv : N%5=4) :
    ordinaryRank 5 i.val N = C 5 1 i.val * pureRatio 5 2 (N-4) := by
  apply dropPure 5 2 4 _ N _ 4 (by decide) (by decide) (by decide) _ hn hv
  intro n _ v
  have t := equation5 1 n i
  simp [sigma,Lattice.T] at t
  rw [pureFormula5 _ _ (by omega)] at t
  simp [pure5,C,diff] at t ⊢
  grind

theorem p53 (N : Int) (i : Fin 5) (hn : 0≤N) (hv : N%5=1) :
    ordinaryRank 5 i.val N = -C 5 1 i.val * mixedRatio 5 2 2 1 (N-6)
      + Z 5 1 2 i.val * mockSeries 5 2 true (N-(-4)) := by
  apply dropMixed 5 2 1 _ N _ _ 6 (-4) 2 1 true (by decide) (by decide) (by decide) _ hn hv
  intro n _ v
  have t := equation5 1 n i
  simp [sigma,Lattice.T] at t
  rw [mixedFormula5] at t
  · simp [sigma] at t
    rw [mockPhiConv, productRatio _ _ _ 2 1 (by unfold admissible;decide) (by decide) (by decide)] at t
    have z : diff (dd 5 2 4) i.val = -Z 5 1 2 i.val := by
      exact (show ∀ i : Fin 5, diff (dd 5 2 4) i.val = -Z 5 1 2 i.val by decide +kernel) i
    rw [z] at t
    simp [C,diff,pure5,twist,rise] at t ⊢
    grind
  · simp;omega

theorem zero7 (N : Int) (i : Fin 7) (hn : 0≤N) (hv : N%7=3) :
    ordinaryRank 7 i.val N=0 := by
  apply dropZeroChannel 7 1 3 _ N (by decide) _ hn hv
  intro n _ e
  have t := equation7 0 n i
  simp [sigma,Lattice.T] at t
  rw [vanishing7 _ (by omega)] at t
  omega

theorem p71 (N : Int) (i : Fin 7) (hn : 0≤N) (hv : N%7=2) :
    ordinaryRank 7 i.val N = U 7 i.val * pureRatio 7 1 (N-2) := by
  apply dropPure 7 1 2 _ N _ 2 (by decide) (by decide) (by decide) _ hn hv
  intro n _ v
  have t := equation7 0 n i
  simp [sigma,Lattice.T] at t
  rw [pureFormula7 _ _ (by omega)] at t
  simp [pure7,U,diff,show n+6-8=n-2 by omega] at t ⊢
  grind

theorem p73 (N : Int) (i : Fin 7) (hn : 0≤N) (hv : N%7=6) :
    ordinaryRank 7 i.val N = (U 7 i.val+C 7 2 i.val) * pureRatio 7 2 (N-6) := by
  apply dropPure 7 2 6 _ N _ 6 (by decide) (by decide) (by decide) _ hn hv
  intro n _ v
  have t := equation7 1 n i
  simp [sigma,Lattice.T] at t
  rw [pureFormula7 _ _ (by omega)] at t
  simp [pure7,U,C,diff,show n+2-8=n-6 by omega] at t ⊢
  grind

theorem p74 (N : Int) (i : Fin 7) (hn : 0≤N) (hv : N%7=1) :
    ordinaryRank 7 i.val N = -C 7 2 i.val * pureRatio 7 3 (N-8) := by
  apply dropPure 7 3 1 _ N _ 8 (by decide) (by decide) (by decide) _ hn hv
  intro n _ v
  have t := equation7 2 n i
  simp [sigma,Lattice.T] at t
  rw [pureFormula7 _ _ (by omega)] at t
  simp [pure7,C,diff] at t ⊢
  grind

theorem p70 (N : Int) (i : Fin 7) (hn : 0≤N) (hv : N%7=0) :
    ordinaryRank 7 i.val N =
     (C 7 1 i.val-U 7 i.val)*mixedRatio 7 1 2 3 (N-0)
      + (2*U 7 i.val-C 7 1 i.val)*mockSeries 7 1 false (N-0) := by
  apply dropMixed 7 1 0 _ N _ _ 0 0 2 3 false (by decide) (by decide) (by decide) _ hn hv
  intro n _ v
  have t := equation7 0 n i
  simp [sigma,Lattice.T] at t
  rw [mixedFormula7] at t
  · simp at t
    rw [mockFullConv,productRatio _ _ _ 2 3 (by unfold admissible;decide) (by decide) (by decide)] at t
    simp [U,C,diff,cone7,axial7,twist,rise] at t ⊢
    grind
  · simp;omega

theorem p76 (N : Int) (i : Fin 7) (hn : 0≤N) (hv : N%7=5) :
    ordinaryRank 7 i.val N =
     -(U 7 i.val+C 7 3 i.val)*mixedRatio 7 2 3 1 (N-12)
      + (C 7 2 i.val-C 7 3 i.val)*mockSeries 7 2 true (N-(-2)) := by
  apply dropMixed 7 2 5 _ N _ _ 12 (-2) 3 1 true (by decide) (by decide) (by decide) _ hn hv
  intro n _ v
  have t := equation7 1 n i
  simp [sigma,Lattice.T] at t
  rw [mixedFormula7] at t
  · simp at t
    rw [mockPhiConv,productRatio _ _ _ 3 1 (by unfold admissible;decide) (by decide) (by decide)] at t
    simp [U,C,diff,cone7,axial7,twist,rise] at t ⊢
    grind
  · simp;omega

theorem p72 (N : Int) (i : Fin 7) (hn : 0≤N) (hv : N%7=4) :
    ordinaryRank 7 i.val N =
     C 7 1 i.val * mixedRatio 7 3 1 2 (N-4)
      + (C 7 1 i.val-C 7 2 i.val)*mockSeries 7 3 true (N-(-10)) := by
  apply dropMixed 7 3 4 _ N _ _ 4 (-10) 1 2 true (by decide) (by decide) (by decide) _ hn hv
  intro n _ v
  have t := equation7 2 n i
  simp [sigma,Lattice.T] at t
  rw [mixedFormula7] at t
  · simp at t
    rw [mockPhiConv,productRatio _ _ _ 1 2 (by unfold admissible;decide) (by decide) (by decide)] at t
    simp [C,diff,cone7,axial7,twist,rise] at t ⊢
    grind
  · simp;omega
#print axioms zero5
#print axioms zero7
#print axioms p50
#print axioms p51
#print axioms p52
#print axioms p53
#print axioms p70
#print axioms p71
#print axioms p72
#print axioms p73
#print axioms p74
#print axioms p76
