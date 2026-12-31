import DissectRank

/-!
All-energy specialization z=q^(pr), v=q^(p^2) in the first family.
N is a doubled weight. Positive r with 2r<p covers every required mock term.
-/
namespace OPAC.Dissect
noncomputable section

def mockCone (p r N : Int) (x : Int × Int) :=
  Tiles.cone x.1 x.2 ∧ p*p*Lattice.Q x.1 x.2+2*p*r*(x.1-x.2)=N
instance (p r N : Int) : DecidablePred (mockCone p r N) := fun z => by unfold mockCone;infer_instance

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

theorem finiteMockCone (p r N : Int) (h : 0<r ∧ 2*r<p) : Small (mockCone p r N) := by
  let l := box N.natAbs
  refine ⟨l.flatMap (fun a => l.map (Prod.mk a)),?_⟩
  rintro ⟨a,b⟩ ⟨c,e⟩
  change p*p*Lattice.Q a b+2*p*r*(a-b)=N at e
  have z := (latticeBounds a b).2 c
  have := mockBound p r h (Lattice.Q a b) (a-b) (by omega) (by omega)
  exact List.mem_flatMap.mpr ⟨a,boxSpec (by omega) (by omega),
    List.mem_map.mpr ⟨b,boxSpec (by omega) (by omega),rfl⟩⟩

def mockSign (x : Int × Int) := sigma (x.1+x.2 + if x.1<0 then 1 else 0)
def mockQ (p r N : Int) (h : 0<r ∧ 2*r<p) :=
  total (enum (finiteMockCone p r N h)) mockSign

#print axioms finiteMockCone
end
end OPAC.Dissect
