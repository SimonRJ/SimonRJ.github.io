import DissectMass
import MixedMock
namespace OPAC.Dissect
noncomputable section
open Port (G geo geoSmall)
open Lattice (Q T)
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def directed (p r : Int) (g : G) := g.1 && special p r g.2.1 g.2.2
def line (p r N a : Int) := atN N (p*p*T a+2*p*r*a) (sigma a)
def jacobi (p r N : Int) := evalZ (line p r N)
def mTerm (p r N : Int) (x : Pair) :=
    atN N (p*p*Q x.1 x.2 + 2*p*r*(x.1-x.2)) (coneWeight x.1 x.2)
def bTerm (p r N : Int) (x : Pair) := if x.1=0 then line p r N (-x.2) else 0

theorem mFacts (p r N : Int) (h : 0<r ∧ 2*r<p) :
    finite (mTerm p r N) ∧ evalZ (mTerm p r N) = mockQ p r N h := by
  have v (x : Pair) (a : mTerm p r N x ≠ 0) : mockCone p r N x := by
    simp only [mTerm,atN,coneWeight] at a
    unfold mockCone Tiles.cone;grind
  constructor
  · exact (finiteMockCone _ _ N h).sub v
  rw [evalEnum (finiteMockCone _ _ N h) _ v]
  apply totalBy
  intro x hx
  have a := (enumMem _ _).mp hx
  simp only [mTerm,atN,a.2,↓reduceIte,coneWeight,sigma,mockSign]
  have t : (0≤x.1 ∧ 0≤x.2) ∨ (x.1<0 ∧ x.2<0) := a.1
  (repeat' split) <;> omega

theorem bFacts (p r N : Int) (h : 0<r ∧ 2*r<p) :
    finite (bTerm p r N) ∧ evalZ (bTerm p r N) = jacobi p r N := by
  let u (a : Int) : Pair := (0,-a)
  let v (x : Pair) := -x.2
  have bound (a : Int) (w : line p r N a≠0) : a ∈ box (N.natAbs+2) := by
    have e : p*p*T a + 2*p*r*a=N := by unfold line atN at w;grind
    have y := triangleBounds a
    have z : 0≤T a+a := by unfold T;have := (triangleBounds (-a)).1;unfold T at *;grind
    have x := mockBound p r h (T a) a y.1 (by omega)
    exact boxSpec (by omega) (by omega)
  have fin : finite (bTerm p r N) := by
    refine ⟨(box (N.natAbs+2)).map u,?_⟩
    rintro ⟨a,b⟩ m
    simp [bTerm] at m
    exact List.mem_map.mpr ⟨-b,bound _ m.2, by simp [u,m.1]⟩
  refine ⟨fin,?_⟩
  let P := fun x => bTerm p r N x ≠ 0
  have m : Small P := fin
  letI : DecidablePred P := fun x => inferInstanceAs (Decidable (bTerm p r N x ≠ 0))
  rw [evalEnum m (bTerm p r N) (fun x hx => hx)]
  rw [pull (enum m) (Pick.noRepeat _) _ u v (by intro x;simp [u,v])]
  · apply extEval;intro a;simp [u,bTerm]
  · intro y hy;exact (enumMem m _).mpr hy
  · rintro ⟨a,b⟩ _ hx;simp [bTerm] at hx;simp [u,v,hx.1]

theorem coneIdentity5 (r N : Int) (h : 0<r ∧ 2*r<5) :
    mass N (directed 5 r) =
      jacobi 5 r (N-(4-2*r*r)) - mockQ 5 r (N-(4-2*r*r)) h := by
  let u (x : Pair) : G := (true,-1+r-5*x.1,-1-r-5*x.2)
  let v (g : G) : Pair := ((-1+r-g.2.1)/5,(-1-r-g.2.2)/5)
  rw [transfer N _ u v]
  · let M := N-(4-2*r*r)
    obtain ⟨a,e⟩ := mFacts 5 r M h
    obtain ⟨b,f⟩ := bFacts 5 r M h
    rw [←e,←f]
    have w := evalLinear (-1) 1 _ _ a b
    rw [show evalZ (bTerm 5 r M) - evalZ (mTerm 5 r M) =
      -1 * evalZ (mTerm 5 r M) + 1 * evalZ (bTerm 5 r M) by omega,←w]
    apply extEval
    rintro ⟨s,t⟩
    obtain ⟨eq,sg⟩ := shiftCone5 s t r (by omega)
    have corr := corrections t r
    simp only [u,geoMass,↓reduceIte,eq,sg,mTerm,bTerm,line,atN,M]
    (repeat' split) <;> grind
  · intro x;apply Prod.ext <;> simp [u,v] <;> omega
  · rintro ⟨f,a,b⟩ _ g
    simp [directed,special5] at g
    simp [u,v];grind
  · intro x _;simp [directed,u,special5];omega

theorem coneIdentity7 (r N : Int) (h : 0<r ∧ 2*r<7) :
    mass N (directed 7 r) = mockQ 7 r (N-(8-2*r*r)) h -
      (if r>1 then jacobi 7 r (N-(8-2*r*r)) else 0) := by
  let u (x : Pair) : G := (true,1+r+7*x.2,1-r+7*x.1)
  let v (g : G) : Pair := ((g.2.2-1+r)/7,(g.2.1-1-r)/7)
  rw [transfer N _ u v]
  · let M := N-(8-2*r*r)
    obtain ⟨a,e⟩ := mFacts 7 r M h
    obtain ⟨b,f⟩ := bFacts 7 r M h
    rw [←e,←f]
    have w := evalLinear 1 (if r>1 then -1 else 0) _ _ a b
    rw [show evalZ (mTerm 7 r M) - (if r>1 then evalZ (bTerm 7 r M) else 0) =
      1 * evalZ (mTerm 7 r M) + (if r>1 then -1 else 0) * evalZ (bTerm 7 r M)
      by split <;> omega,←w]
    apply extEval
    rintro ⟨s,t⟩
    obtain ⟨eq,sg⟩ := shiftCone7 t s r (by omega)
    have corr := corrections t r
    have sym : coneWeight t s = coneWeight s t := by
      unfold coneWeight;rw [Int.add_comm t s];grind
    have eq' : Q t s=Q s t := by unfold Q;grind
    simp only [u,geoMass,↓reduceIte,eq,sg,mTerm,bTerm,line,atN,M,sym,eq']
    (repeat' split) <;> grind
  · intro x;apply Prod.ext <;> simp [u,v] <;> omega
  · rintro ⟨f,a,b⟩ _ g
    simp [directed,special7] at g
    simp [u,v];grind
  · intro x _;simp [directed,u,special7];omega
