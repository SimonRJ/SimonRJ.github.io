import DissectRank
namespace OPAC.Dissect
noncomputable section

theorem mockPos (p r : Int) (h : 0<r ∧ 2*r<p) :
    1≤2*p*r ∧ 1≤p*p-2*p*r := by
  have t := Int.mul_pos (show 0<2*p by omega) h.1
  have z := Int.mul_pos (show 0<p by omega) (show 0<p-2*r by omega)
  rw [show p*(p-2*r)=p*p-2*p*r by grind] at z
  omega

theorem mockBound (p r : Int) (h : 0<r ∧ 2*r<p) (w i : Int)
    (u : 0≤w) (g : -w≤i) : w ≤ p*p*w+2*p*r*i := by
  obtain ⟨v,z⟩ := mockPos p r h
  have a := Int.mul_nonneg (show 0≤p*p-2*p*r-1 by omega) u
  have b := Int.mul_nonneg (show 0≤2*p*r by omega) (show 0≤w+i by omega)
  grind

