import DissectJacobi
namespace OPAC.Dissect
open Lattice (T Q D)
set_option maxHeartbeats 0
set_option maxRecDepth 50000

/-! Lattice substitutions and a coefficientwise quintuple product.
    All q-exponents in the energy identities are doubled. -/

def pent (m : Int) := m*(3*m+1)
def coneWeight (a b : Int) :=
   if a≥0 ∧ b≥0 then sigma (a+b)
   else if a<0 ∧ b<0 then -sigma (a+b) else 0

theorem center7 (a b : Int) :
    D (1+7*a) (1+7*b) = 8+49*D a b ∧
      sigma ((1+7*a)+(1+7*b))=sigma (a+b) := by
  constructor
  · unfold D;grind
  · unfold sigma;split <;> split <;> omega

theorem center5 (a b : Int) :
    Q (-1-5*a) (-1-5*b) = 4+25*Q a b ∧
      coneWeight (-1-5*a) (-1-5*b) = -coneWeight a b := by
  constructor
  · unfold Q;grind
  · unfold coneWeight sigma;(repeat' split) <;> omega

theorem pureResidue7 : ∀ a b : Fin 7, D a.val b.val%7=8%7 → a.val=1 ∧ b.val=1 :=
  by decide +kernel
theorem pureResidue5 : ∀ a b : Fin 5, Q a.val b.val%5=4 → a.val=4 ∧ b.val=4 :=
  by decide +kernel

theorem pureD (a b : Int) (h : D a b%7=8%7) :
    a=1+7*(a/7) ∧ b=1+7*(b/7) := by
  have h' : D (a%7) (b%7)%7=8%7 := (heightMod true a b 7).trans h
  have v := pureResidue7 (res 7 a (by decide)) (res 7 b (by decide)) (by simpa using h')
  unfold res at v; simp only at v;omega

theorem pureQ (a b : Int) (h : Q a b%5=4) :
    a= -1-5*((-1-a)/5) ∧ b= -1-5*((-1-b)/5) := by
  have h' : Q (a%5) (b%5)%5=4 := (heightMod false a b 5).trans h
  have v := pureResidue5 (res 5 a (by decide)) (res 5 b (by decide)) (by simpa using h')
  unfold res at v; simp only at v;omega

theorem shiftCone7 (m n r : Int) (hr : 1≤r ∧ r≤3) :
    Q (1+r+7*m) (1-r+7*n)=8-2*r*r+49*Q m n-14*r*(m-n) ∧
    coneWeight (1+r+7*m) (1-r+7*n) =
       coneWeight m n - if r>1 ∧ n=0 then sigma m else 0 := by
  constructor
  · unfold Q;grind
  · unfold coneWeight sigma;(repeat' split) <;> omega

theorem shiftCone5 (m n r : Int) (hr : 1≤r ∧ r≤2) :
    Q (-1+r-5*m) (-1-r-5*n)=4-2*r*r+25*Q m n+10*r*(m-n) ∧
    coneWeight (-1+r-5*m) (-1-r-5*n) =
       -coneWeight m n + if m=0 then sigma n else 0 := by
  constructor
  · unfold Q;grind
  · unfold coneWeight sigma;(repeat' split) <;> omega

theorem special7 (a b r : Int) :
    special 7 r a b=true ↔
    a=1+r+7*((a-1-r)/7) ∧ b=1-r+7*((b-1+r)/7) := by
  simp [special]; omega
theorem special5 (a b r : Int) :
    special 5 r a b=true ↔
    a= -1+r-5*((-1+r-a)/5) ∧ b= -1-r-5*((-1-r-b)/5) := by
  simp [special]; omega

theorem corrections (a r : Int) :
    49*Q a 0-14*r*(a-0)=49*T (-a)+14*r*(-a) ∧
    25*Q 0 a+10*r*(0-a)=25*T (-a)+10*r*(-a) ∧
    sigma a = sigma (-a) := by
  unfold Q T sigma
  constructor
  · grind
  constructor
  · grind
  · split <;> split <;> omega

-- Pairs of axis terms after negating the summation variable on one side.
def quint (m : Int) (b : Bool) := m*(3*m-1) + if b then 2*m else 0
def power (m : Int) (b : Bool) := 3*m + if b then 1 else 0

theorem axisD7 (m h : Int) :
    pent 1 + 49*pent m = pent (1+7*m) ∧
    pent (1-h-7*m)=4+3*h*h-7*h+49*quint m false+14*h*power m false ∧
    pent (1+h+7*m)=4+3*h*h-7*h+49*quint m true +14*h*power m true := by
  simp only [pent,quint,power,↓reduceIte,Bool.false_eq_true];grind

theorem axisD5 (m h : Int) :
    pent (-1)+25*pent (-m)=pent (-1+5*m) ∧
    pent (-1+h+5*m)=2+3*h*h-5*h+25*quint m false+10*h*power m false ∧
    pent (-1-h-5*m)=2+3*h*h-5*h+25*quint m true +10*h*power m true := by
  simp only [pent,quint,power,↓reduceIte,Bool.false_eq_true];grind

theorem axisSign (a m r : Int) :
    sigma ((1+7*a)+(1+2*r+7*m))=sigma (a+m) ∧
    sigma ((1+7*a)+(1-2*r-7*m))=sigma (a+m) ∧
    sigma ((-1+5*a)+(-1+r+5*m))=sigma (a+m+r) ∧
    sigma ((-1+5*a)+(-1-r-5*m))=sigma (a+m+r) := by
  unfold sigma;repeat' apply And.intro
  all_goals split <;> split <;> omega

/- Clearing j(y;t) in the quintuple product leaves the signed identity
   j(y;t) sum_m (-1)^m t^(m(3m-1)/2) y^(3m) (1+y t^m)
     = (sum_l (-1)^l t^(l(3l+1)/2)) j(y^2;t).
   In a left term the exponent of y fixes the Jacobi index.
   In a right term the Jacobi index is half the y-exponent.
   This match works for every coefficient, including negative powers. -/
inductive QT
| left (m : Int) (b : Bool)
| right (l : Int)
deriving DecidableEq

def qtSlice (i N : Int) : QT → Prop
| .left m b => quint m b + T (i - power m b) = N
| .right l => i%2=0 ∧ pent l + T (i/2)=N

def qtSign (i : Int) : QT → Int
| .left m b => m + (i - power m b)
| .right l => l + i/2 + 1

def qtSwap (i : Int) : QT → QT
| .left m b =>
    if i%2=0 then .right (if b then i/2-1-2*m else 2*m-i/2)
    else .left (i/2-m) (!b)
| .right l =>
    if (l+i/2)%2=0 then .left ((l+i/2)/2) false
    else .left ((i/2-1-l)/2) true

theorem leftEven (m s : Int) (b : Bool) :
    quint m b + T (2*s-power m b) =
      pent (if b then s-1-2*m else 2*m-s) + T s := by
  cases b <;> simp [quint,power,T,pent] <;> grind
theorem leftOdd (m s : Int) (b : Bool) :
    quint (s-m) (!b) + T (2*s+1-power (s-m) (!b)) =
    quint m b + T (2*s+1-power m b) := by
  cases b <;> simp [quint,power,T] <;> grind

theorem leftValid (i N m : Int) (b : Bool) (h : qtSlice i N (.left m b)) :
    qtSlice i N (qtSwap i (.left m b)) := by
  simp only [qtSlice] at h
  by_cases a : i%2=0
  · simp only [qtSwap,a,↓reduceIte,qtSlice,true_and]
    rw [←leftEven,show 2*(i/2)=i by omega];exact h
  · simp only [qtSwap,a,↓reduceIte,qtSlice]
    have u := leftOdd m (i/2) b
    rw [show 2*(i/2)+1=i by omega] at u
    exact u.trans h

def quintuple (i N : Int) : Match (qtSlice i N) (qtSign i) := by
  refine ⟨qtSwap i,?_⟩
  intro x h
  cases x with
  | left m b =>
    refine ⟨leftValid i N m b h,?_⟩
    cases b <;> by_cases a : i%2=0 <;> simp [qtSwap,qtSign,a,power] <;>
      (repeat' split) <;> try omega
    all_goals simp;omega
  | right l =>
    obtain ⟨even,eq⟩ := h
    have inverse : qtSwap i (qtSwap i (.right l)) = .right l ∧
        qtSign i (qtSwap i (.right l))%2 ≠ qtSign i (.right l)%2 := by
      by_cases b : (l+i/2)%2=0 <;> simp [qtSwap,b,even,qtSign,power] <;> omega
    refine ⟨?_,inverse⟩
    unfold qtSwap
    by_cases a : (l+i/2)%2=0 <;> simp only [a,↓reduceIte]
    · simp only [qtSlice]
      have v := leftEven ((l+i/2)/2) (i/2) false
      simp only [Bool.false_eq_true,↓reduceIte,show 2*(i/2)=i by omega,
        show 2*((l+i/2)/2)-i/2=l by omega] at v
      exact v.trans eq
    · simp only [qtSlice]
      have v := leftEven ((i/2-1-l)/2) (i/2) true
      simp only [↓reduceIte,show 2*(i/2)=i by omega,
        show i/2-1-2*((i/2-1-l)/2)=l by omega] at v
      exact v.trans eq
#print axioms pureQ
#print axioms pureD
#print axioms shiftCone7
#print axioms shiftCone5
#print axioms axisD7
#print axioms axisD5
#print axioms quintuple

theorem pentLower (m : Int) : T m ≤ pent m := by
  have h := (triangleBounds (-m)).1
  unfold T pent at *
  grind
theorem qtSmall (i N : Int) : Small (qtSlice i N) := by
  let l := box (N.natAbs+1)
  refine ⟨l.map QT.right ++ (l.map (fun x => QT.left x false) ++ l.map (fun x => QT.left x true)),?_⟩
  intro x h
  cases x with
  | left m b =>
    change quint m b + T (i - power m b)=N at h
    have h1 := triangleBounds m
    have h2 := (triangleBounds (i-power m b)).1
    have h3 : T m ≤ quint m b := by
      cases b
      · have sq : 0≤m*m := by
          by_cases hm : 0≤m
          · exact Int.mul_nonneg hm hm
          · have := Int.mul_nonneg (show 0≤ -m by omega) (show 0≤ -m by omega)
            grind
        simp [T,quint];grind
      · have := pentLower m
        unfold pent at this
        simp [quint];grind
    have v : m ∈ l := boxSpec (by omega) (by omega)
    cases b <;> simp [v]
  | right m =>
    have h1 := triangleBounds m
    have h2 := (triangleBounds (i/2)).1
    have h3 := pentLower m
    have eq := h.2
    have v : m ∈ l := boxSpec (by omega) (by omega)
    simp [v]

#print axioms qtSmall

#print axioms sineSeven
#print axioms sineFive
#print axioms inverseSeven
#print axioms inverseFive
#print axioms latticeEval
#print axioms unmarked
#print axioms rankEq
#print axioms axisSign
#print axioms special5
#print axioms special7
#print axioms corrections
#print axioms center7
#print axioms center5
