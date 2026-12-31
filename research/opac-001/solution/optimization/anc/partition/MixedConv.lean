import MixedPhi
import DissectGen

/-!
The mock factors as one-variable series in doubled weights. The second
coordinate j indexes the geometric denominator, and the Boolean selects
whether the contribution of the empty partition at j=0 is removed.
-/
namespace OPAC.Dissect
noncomputable section

abbrev MockInput := Shape × Int
def mockFactor (z : MockInput) := IsPart z.1 ∧ 0≤z.2
def mockEnergy (p r : Int) (z : MockInput) :=
  p*p*(2*(z.1.sum:Int)) + 2*p*r*(rank z.1+z.2)
def mockMultiplicity (b : Bool) (z : MockInput) : Int :=
  if b ∧ z=([],0) then 0 else 1
def mockSeries (p r : Int) (b : Bool) : Series :=
  gen mockFactor (mockEnergy p r) (mockMultiplicity b)

theorem mockLower (p r : Int) (h : 0<r ∧ 2*r<p) (z : MockInput)
    (g : mockFactor z) :
    (z.1.sum:Int)+z.2 ≤ 2*p*r*((z.1.sum:Int)+z.2) ∧
    2*p*r*((z.1.sum:Int)+z.2) ≤ mockEnergy p r z := by
  obtain ⟨u,v⟩ := mockPos p r h
  obtain ⟨a,b⟩ := g
  have w : 0≤rank z.1+(z.1.sum:Int) := by
    have := cutSpec (xs:=z.1) a
    change 0 ≤ (width z.1:Int)-z.1.length+(z.1.sum:Int)
    omega
  have m := Int.mul_nonneg (show 0≤2*p*r-1 by omega) (show 0≤(z.1.sum:Int)+z.2 by omega)
  have y := Int.mul_nonneg (show 0≤p*p-2*p*r by omega) (show 0≤(z.1.sum:Int) by omega)
  have t := Int.mul_nonneg (show 0≤2*p*r by omega) w
  unfold mockEnergy
  constructor <;> grind

theorem mockProper (p r : Int) (h : 0<r ∧ 2*r<p) :
    properS mockFactor (mockEnergy p r) := by
  constructor
  · intro z g
    have := mockLower p r h z g
    have := g.2;omega
  · intro N
    refine ⟨(shapes N.natAbs).flatMap fun x => (box N.natAbs).map (Prod.mk x),?_⟩
    intro z g
    have := mockLower p r h z g.1
    have a : 0≤z.2 := g.1.2
    exact List.mem_flatMap.mpr ⟨z.1,shapesSpec g.1.1 (by omega),
      List.mem_map.mpr ⟨z.2,boxSpec (by omega) (by omega),rfl⟩⟩

theorem mockRegular (p r : Int) (h : 0<r ∧ 2*r<p) (b : Bool) :
    regular (mockSeries p r b) := by
  intro n a
  rw [mockSeries,evalGen _ _ _ _ [] (by simp) (by simp)]
  · rfl
  · intro x g e
    have := (mockProper p r h).1 x g;omega

theorem mockBelow (p r : Int) (h : 0<r ∧ 2*r<p) (j : Int) (e : j<2*p*r) :
    mockSeries p r true j=0 := by
  classical
  let l := enum ((mockProper p r h).2 j)
  have mem (x : MockInput) : x∈l ↔ mockFactor x ∧ mockEnergy p r x≤j := enumMem _ _
  rw [mockSeries,evalGen _ _ _ _ l (Pick.noRepeat _)
      (fun x v => ((mem _).mp v).1) (fun x v a => (mem _).mpr ⟨v,Int.le_of_eq a⟩)]
  apply zeroTotal
  intro x v
  obtain ⟨g,w⟩ := (mem x).mp v
  have z : (x.1.sum:Int)+x.2 < 1 := by
    have t := (mockLower p r h x g).2
    by_cases q : 1≤(x.1.sum:Int)+x.2
    · have := Int.mul_le_mul_of_nonneg_left q (show 0≤2*p*r by have := mockPos p r h;omega)
      omega
    · omega
  have := g.2
  have := cutSpec (xs:=x.1) g.1
  have a : x=([],0) := Prod.ext (List.length_eq_zero_iff.mp (by omega)) (by omega)
  simp [mockMultiplicity,a,atN]

theorem mockFactorization (p r N : Int) (h : 0<r ∧ 2*r<p) (b : Bool) :
    conv (jacobi p r) (mockSeries p r b) N =
      total (enum (finiteMockPart p r N h)) (fun z => sigma z.1*mockMultiplicity b z.2) := by
  rw [jacAsGen,mockSeries,genConv _ _ _ _ _ _ (jProper p r h) (mockProper p r h)]
  have eq (z : MockPart) : jWeight p r z.1+mockEnergy p r z.2 =
      p*p*(Lattice.T z.1+2*(z.2.1.sum:Int))+2*p*r*(rank z.2.1+z.1+z.2.2) := by
    unfold jWeight mockEnergy;grind
  rw [evalGen _ _ _ _ (enum (finiteMockPart p r N h)) (Pick.noRepeat _)]
  · apply totalBy
    intro z a
    have v := (enumMem _ _).mp a
    rw [atN,eq,ite_eq_left v.2.2]
  · intro z a
    have v := (enumMem _ _).mp a
    exact ⟨trivial,v.1,v.2.1⟩
  · rintro z ⟨_,v⟩ a
    exact (enumMem _ _).mpr ⟨v.1,v.2,(eq z).symm.trans a⟩

theorem mockFullConv (p r N : Int) (h : 0<r ∧ 2*r<p) :
    mockJRank p r N h = conv (jacobi p r) (mockSeries p r false) N := by
  rw [mockFactorization p r N h]
  simp [mockJRank,mockMultiplicity]

theorem mockPhiConv (p r N : Int) (h : 0<r ∧ 2*r<p) :
    mockPhi p r N h = conv (jacobi p r) (mockSeries p r true) N := by
  rw [mockFactorization p r N h,mockPhi]
  apply totalBy
  intro x _
  by_cases e : x.2=([],0) <;> simp [mockMultiplicity,e]

#print axioms mockRegular
#print axioms mockBelow
#print axioms mockFullConv
#print axioms mockPhiConv
end
end OPAC.Dissect
