import MixedResidue

/-! Supplementary scalar calculations for the dissection proofs.
These include the unscaled Euler square, the Jacobi quasi-periodicity,
and the powers used in the short verification of the quintuple product. -/
namespace OPAC.Dissect
noncomputable section
open Lattice (T)
set_option maxRecDepth 10000
set_option maxHeartbeats 500000

theorem pureLeading7 : ∀ i : Fin 7,
    rankCount 7 1 i.val - rankCount 7 1 0=U 7 i.val ∧
    rankCount 7 3 i.val - rankCount 7 3 0=U 7 i.val+C 7 2 i.val ∧
    rankCount 7 4 i.val - rankCount 7 4 0= -C 7 2 i.val := by decide +kernel

theorem pentProperOne : properS (fun _ : Int => True) (fun a => 1*1*pent a) := by
  constructor
  · intro a _
    have := pentLower a;have := (triangleBounds a).1
    dsimp;omega
  intro N
  refine ⟨box (N.natAbs+2),?_⟩
  rintro a ⟨_,v⟩
  have := pentLower a;have t := triangleBounds a
  dsimp at v;exact boxSpec (by omega) (by omega)

theorem unmarkedAll (N : Int) :
    mass N isQ=conv (Euler 1) (Euler 1) N ∧
    mass N isD=conv (Euler 1) (Euler 1) N ∧
    2*mass N isQ+4*mass N isD=6*mass N isQ := by
  have p : conv (Euler 1) (Euler 1)= eulerSquare 1 := by
    rw [prodEuler _ (by decide)]
    unfold pentSeries
    rw [genConv _ _ _ _ _ _ pentProperOne pentProperOne]
    funext t
    apply extEval
    rintro ⟨a,b⟩
    simp [sigProduct,Int.mul_add]
  rw [equalMass,squareEval,p]
  omega

theorem jTranslate (p h : Int) (hh : 0<h ∧ h<p) (N : Int) :
    jacobi p (p+h) N= -jacobi p h (N+2*p*h) := by
  let f := line p h (N+2*p*h)
  have a : finite f := trueFinite sigma _ (jProperWide _ _ hh)
  obtain ⟨hf,he⟩ := relabel f (fun x => x+1) (fun x => x-1) (by simp) (by simp) a
  have t : evalZ (fun x => -f (x+1)) = -evalZ f := by
    rw [he]
    simpa [Function.comp_def] using evalLinear (-1) 0 _ _ hf hf
  unfold jacobi
  rw [←show evalZ (line p h (N+2*p*h))=evalZ f by rfl] at t
  rw [←t]
  apply extEval
  intro x
  have w : p*p*T (x+1)+2*p*h*(x+1) = p*p*T x+2*p*(p+h)*x+2*p*h := by unfold T;grind
  simp only [line,f,w,atN,sigma]
  split <;> split <;> (try split) <;> (try split) <;> omega

theorem quintPowers (i m : Int) :
    quint m false+T (i-power m false)=12*m*m+2*(1-3*i)*m+T i ∧
    quint m true+T (i-power m true)=12*m*m+2*(5-3*i)*m+T (i-1) ∧
    sigma (m+(i-power m false))=sigma i ∧
    sigma (m+(i-power m true))= -sigma i := by
  simp [quint,power,T,sigma]
  repeat' apply And.intro
  all_goals grind

-- F(ty) = t^(-1) y^(-4) F(y) on the two sides, in doubled energies.
theorem quintStepL (m n : Int) (b : Bool) :
    power (m+1) b + (n+1)=power m b + n + 4 ∧
    quint (m+1) b+T (n+1)=quint m b+T n+2*(power m b+n)+2 ∧
    sigma ((m+1)+(n+1))=sigma (m+n) := by
  cases b <;> simp [quint,power,T,sigma] <;> grind

theorem quintStepR (l n : Int) :
    2*(n+2)=2*n+4 ∧ pent l+T (n+2)=pent l+T n+2*(2*n)+2 ∧
    sigma (l+(n+2))=sigma (l+n) := by
  unfold T sigma;grind

#print axioms pureLeading7
#print axioms unmarkedAll
#print axioms jTranslate
#print axioms quintPowers
#print axioms quintStepL
#print axioms quintStepR
end
end OPAC.Dissect
