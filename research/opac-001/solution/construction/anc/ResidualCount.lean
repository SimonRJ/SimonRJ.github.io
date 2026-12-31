import SelectStrip
namespace Strip
def spare (h L : Int) := L%(2*(2*h+1))
def skipSize (h L : Int) :=
  if spare h L ≥ 2*h+1 ∧ spare h L%2=1 then 2*h+1 else 0
def remaining (h L : Int) := spare h L-skipSize h L
def place (h L i : Int) :=
  side h L + i + if 2*i ≥ remaining h L then skipSize h L else 0
theorem noSide {h L x : Int} (hp : h=2 ∨ h=3) (hx : 0≤x ∧ x<L)
    (inactive : ¬active h L x) : side h L ≤ x ∧ side h L ≤ L-1-x := by
  have left (y : Int) (hy : 0≤y) (small : y<side h L) : fits h L y (y/(2*h+1)*(2*h+1)) := by
    rcases hp with rfl|rfl <;> simp only [fits,valid,side] at * <;> omega
  constructor
  · apply Classical.byContradiction;intro u
    exact inactive ⟨_,left x hx.1 (by omega)⟩
  · apply Classical.byContradiction;intro u
    have f := reflect (left (L-1-x) (by omega) (by omega))
    rw [show L-1-(L-1-x)=x by omega] at f
    exact inactive ⟨_,f⟩
set_option maxHeartbeats 2000000
theorem sound {h L i : Int} (hp : h=2 ∨ h=3) (l : 0<L)
    (hi : 0≤i ∧ i<remaining h L) :
    0≤place h L i ∧ place h L i<L ∧ ¬active h L (place h L i) := by
  have z : ∀ j, ¬fits h L (place h L i) j := by
    intro j a
    rcases hp with rfl|rfl <;> simp only [fits,valid,place,remaining,skipSize,spare,side] at * <;> omega
  refine ⟨?_,?_,fun ⟨j,e⟩ => z j e⟩ <;>
    rcases hp with rfl|rfl <;> simp only [place,remaining,skipSize,spare,side] at * <;> omega
theorem distinct {h L i j : Int} (hp : h=2 ∨ h=3) (e : place h L i=place h L j) : i=j := by
  have a : 0≤skipSize h L := by unfold skipSize;split <;> omega
  unfold place at e;omega
theorem covers {h L x : Int} (hp : h=2 ∨ h=3) (hx : 0≤x ∧ x<L)
    (inactive : ¬active h L x) :
    ∃ i, (0≤i ∧ i<remaining h L) ∧ place h L i=x := by
  have a := noSide hp hx inactive
  have b : ¬fits h L x ((L-(2*h+1))/2) := fun f => inactive ⟨_,f⟩
  refine ⟨x-side h L-(if 2*x≥L then skipSize h L else 0),?_⟩
  rcases hp with rfl|rfl <;> simp only [fits,valid,place,remaining,skipSize,spare,side] at * <;> omega
#print axioms sound
#print axioms distinct
#print axioms covers
end Strip
