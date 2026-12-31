import MixedSpecial
import DissectCone

/-!
Removing (empty partition, geometric exponent 0) from the mock
partition terms subtracts precisely one copy of the Jacobi series.
This gives the j_r times Phi_r contribution whenever Phi_r has the
constant term subtracted. At p=7 and r=1 we use mockJRank unchanged.
-/
namespace OPAC.Dissect
noncomputable section

def mockPhi (p r N : Int) (h : 0<r ∧ 2*r<p) :=
  total (enum (finiteMockPart p r N h))
    (fun z => if z.2=([],0) then 0 else sigma z.1)

def mockEmpty (p r N : Int) (z : MockPart) :=
  if z.2=([],0) then line p r N z.1 else 0

theorem mockEmptyTotal (p r N : Int) (h : 0<r ∧ 2*r<p) :
    total (enum (finiteMockPart p r N h)) (mockEmpty p r N) = jacobi p r N := by
  let u (a : Int) : MockPart := (a,[],0)
  rw [pull (enum (finiteMockPart p r N h)) (Pick.noRepeat _) (mockEmpty p r N) u Prod.fst (by intro a;rfl)]
  · apply extEval
    intro a;simp [u,mockEmpty]
  · intro a w
    apply (enumMem _ _).mpr
    simp [u,mockEmpty,line,atN] at w
    simp [u,mockPart,IsPart,Valid,rank]
    grind
  · rintro ⟨m,x,j⟩ _ g
    simp [mockEmpty] at g
    simp [u,g.1,g.2.1]

theorem mockMinusJacobi (p r N : Int) (h : 0<r ∧ 2*r<p) :
    mockQ p r N h - jacobi p r N = mockPhi p r N h := by
  rw [mockSpecialization,←mockEmptyTotal p r N h]
  unfold mockJRank mockPhi
  rw [totalSub]
  apply totalBy
  rintro ⟨m,x,j⟩ a
  have w := (enumMem _ _).mp a
  by_cases e : (x,j)=(([] : Shape),(0:Int))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    simp [mockPart,rank] at w
    simp [mockEmpty,line,atN,w]
  · simp only [mockEmpty,ite_eq_right e,Int.sub_zero]

theorem conePhi5 (r N : Int) (h : 0<r ∧ 2*r<5) :
    mass N (directed 5 r) = -mockPhi 5 r (N-(4-2*r*r)) h := by
  rw [coneIdentity5 _ _ h,← mockMinusJacobi]
  omega

theorem conePhi7 (r N : Int) (h : 0<r ∧ 2*r<7) :
    mass N (directed 7 r) =
      if 1<r then mockPhi 7 r (N-(8-2*r*r)) h else mockJRank 7 r (N-(8-2*r*r)) h := by
  rw [coneIdentity7 _ _ h,← mockMinusJacobi,← mockSpecialization]
  split <;> omega

#print axioms mockMinusJacobi
#print axioms conePhi5
#print axioms conePhi7
end
end OPAC.Dissect
