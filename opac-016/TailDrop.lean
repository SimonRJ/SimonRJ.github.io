import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The tail argument in Sections 3–5 of Core. Lean uses the discrete
midpoint inequality, the cell mass comparisons and the polynomial certificate
as explicit inputs. Expectations are finite mixtures of interval laws. -/
namespace TailDrop
open Finset
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {ι : Type*}

/-- A failed drop would force an upper bound on the tail at t.
    u denotes the rounded value w', far and near are densities on their cells. -/
theorem slowDecrease (t z w u d far near tail R : F)
    (hw : 0 < w) (hu : w ≤ u) (hz : z ≤ 2*t+d)
    (sep : t+u ≤ z) (nn : 0 ≤ near) (fail : near < 2*far)
    (last : u*far ≤ R) (before : tail-R ≤ (z-u-t)*near) :
    0 < R ∧ tail ≤ (2*(t+d)/w-1)*R := by
  have up : 0 < u := hw.trans_le hu
  have rp : 0 < R := (mul_pos up (by linarith only [nn,fail] : 0 < far)).trans_le last
  have l : 0 ≤ z-u-t := by linarith only [sep]
  have a : tail-R ≤ (z-u-t)*(2*far) :=
    before.trans (mul_le_mul_of_nonneg_left fail.le l)
  have b : w*far ≤ R :=
    (mul_le_mul_of_nonneg_right hu (by linarith only [nn,fail] : 0 ≤ far)).trans last
  have c := mul_le_mul_of_nonneg_left b l
  have v : w*(tail+R) ≤ 2*(t+d)*R := by
    linarith only [c,mul_le_mul_of_nonneg_left a hw.le,
      mul_le_mul_of_nonneg_right hz rp.le,mul_le_mul_of_nonneg_right hu rp.le]
  refine ⟨rp,?_⟩
  rw [sub_mul,one_mul,div_mul_eq_mul_div]
  apply le_sub_iff_add_le.mpr
  exact (le_div_iff₀ hw).mpr (by linarith only [v])

/-- Discrete midpoint input and the complementary upper bound eliminate R. -/
theorem midpoint (tail R Y Q K err : F)
    (hp : 0 < R) (nn : 0 ≤ tail) (le : Q ≤ Y)
    (upper : tail ≤ K*R) (lower : (Y-err)*R ≤ tail^2) :
    Q-K*tail ≤ err := by
  apply le_of_mul_le_mul_right _ hp
  linarith only [mul_le_mul_of_nonneg_right le hp.le,lower,
      mul_le_mul_of_nonneg_left upper nn]

/-- Rounding bounds for the midpoint and near cells on the raw scale. -/
theorem rounding (m t z u y h : F)
    (hm : -(11: F)/100 ≤ m ∧ m ≤ 11/100)
    (hh : 0 ≤ h ∧ h ≤ 27/1000)
    (hzt : 0 ≤ z-2*t+m ∧ z-2*t+m ≤ h)
    (hw : 3/5 ≤ u ∧ u ≤ 3/5+h)
    (hy : 2*t-z+u+2/3 ≤ y ∧ y ≤ 2*t-z+u+2/3+h)
    (ht : 19/10 ≤ t) :
    2*t-11/100 ≤ z ∧ z ≤ 2*t+137/1000 ∧
    t+u < z ∧ y ≤ 3/5+11/100+2/3+54/1000 ∧
    t+h/2 ≤ ((y+h/2)+(z-u+h/2))/2-1/3 ∧ 2*t-137/1000 ≤ z-h := by
  rcases hm with ⟨a,b⟩
  rcases hh with ⟨c,d⟩
  rcases hzt with ⟨e,f⟩
  rcases hw with ⟨g,i⟩
  rcases hy with ⟨j,k⟩
  repeat' constructor
  all_goals linarith

def avg (S : Finset ι) (mass val : ι → F) : F :=
  ∑ i ∈ S, mass i * val i

theorem avg_le {S : Finset ι} {mass A B : ι → F}
    (hn : ∀ i ∈ S, 0 ≤ mass i) (pointwise : ∀ i ∈ S, A i ≤ B i) :
    avg S mass A ≤ avg S mass B :=
  sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (pointwise i hi) (hn i hi)

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem avg_add (S : Finset ι) (mass A B : ι → F) (a b : F) :
    avg S mass (fun i => a*A i+b*B i) = a*avg S mass A+b*avg S mass B := by
  unfold avg
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem certificate (S : Finset ι) (mass P G H : ι → F) (g e err : F)
    (hn : ∀ i ∈ S, 0 ≤ mass i)
    (hg : 0 ≤ g) (he : 0 ≤ e)
    (pointwise : ∀ i ∈ S, P i ≤ g*G i+e*H i)
    (gBound : avg S mass G ≤ 0) (hBound : avg S mass H ≤ err)
    (margin : e*err < avg S mass P) : False := by
  have p := avg_le hn pointwise
  rw [avg_add] at p
  linarith only [p,margin,mul_nonpos_of_nonneg_of_nonpos hg gBound,
    mul_le_mul_of_nonneg_left hBound he]

/-- From the pointwise certificate and two interval averages to the desired
factor-of-two decrease. The indicator bound is only needed on a failed drop. -/
theorem drop (S : Finset ι) (mass P G H : ι → F)
    (t z w u d far near tail R Y Q g e err : F)
    (hw : 0 < w) (hu : w ≤ u) (hz : z ≤ 2*t+d) (sep : t+u ≤ z)
    (nn : 0 ≤ near) (nt : 0 ≤ tail)
    (last : u*far ≤ R) (before : tail-R ≤ (z-u-t)*near)
    (le : Q ≤ Y) (pl : (Y-err)*R ≤ tail^2)
    (hn : ∀ i ∈ S, 0 ≤ mass i) (hg : 0 ≤ g) (he : 0 ≤ e)
    (pointwise : ∀ i ∈ S, P i ≤ g*G i+e*H i)
    (indicator : near < 2*far → avg S mass G ≤ 0)
    (penalty : avg S mass H ≤ Q-(2*(t+d)/w-1)*tail)
    (margin : e*err < avg S mass P) :
    2*far ≤ near := by
  by_contra! fail
  obtain ⟨rp,upper⟩ := slowDecrease t z w u d far near tail R hw hu hz sep nn fail last before
  have q := midpoint _ _ _ _ _ _ rp nt le upper pl
  exact certificate S mass P G H g e err hn hg he pointwise (indicator fail)
    (penalty.trans q) margin

#print axioms slowDecrease
#print axioms rounding
#print axioms midpoint
#print axioms certificate
#print axioms drop

/-- Sum of monomials obtained when dividing y^(j+1)-m^(j+1) by y-m. -/
def secant (m y : F) : ℕ → F
  | 0 => 1
  | j+1 => y^(j+1)+m*secant m y j

def intervalMoment (m y : F) (j : ℕ) : F :=
  secant m y j / ((j:F)+1)

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem primitive (m y : F) (j : ℕ) :
    (y-m)*secant m y j = y^(j+1)-m^(j+1) := by
  induction j with
  | zero => simp [secant]
  | succ j ih =>
    rw [secant,mul_add,mul_left_comm _ m,ih, pow_succ y (j+1),pow_succ m (j+1)]
    ring

theorem uniform (m y : F) (j : ℕ) :
    (y-m)*(((j:F)+1)*intervalMoment m y j) = y^(j+1)-m^(j+1) := by
  have z : ((j:F)+1) ≠ 0 := (by positivity : 0 < (j:F)+1).ne'
  rw [intervalMoment,mul_div_cancel₀ _ z,primitive]

theorem endpoint (m y : F) (j : ℕ) :
    y^j = ((j:F)+1)*intervalMoment m y j - ((j:F)*m)*intervalMoment m y (j-1) := by
  cases j with
  | zero => simp [intervalMoment,secant]
  | succ j =>
    have x : ((j:F)+1) ≠ 0 := (by positivity : 0 < (j:F)+1).ne'
    have z : (((j+1:ℕ):F)+1) ≠ 0 := (by positivity : 0 < ((j+1:ℕ):F)+1).ne'
    rw [Nat.add_sub_cancel,intervalMoment,mul_div_cancel₀ _ z,secant,
      intervalMoment, Nat.cast_succ,mul_comm _ m,mul_assoc, mul_div_cancel₀ _ x]
    ring

def moments (S : Finset ι) (mass Z : ι → F) (m : F) (j : ℕ) :=
  avg S mass (fun i => intervalMoment m (Z i) j)

def recover (M : ℕ → F) (m : F) (j : ℕ) :=
  ((j:F)+1)*M j - ((j:F)*m)*M (j-1)

theorem transfer (S : Finset ι) (mass Z : ι → F) (m : F) (j : ℕ) :
    avg S mass (fun i => (Z i)^j) = recover (moments S mass Z m) m j := by
  unfold recover moments avg
  rw [mul_sum,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  dsimp only
  rw [endpoint m (Z i) j]
  ring

def poly (n : ℕ) (cs : ℕ → F) (y : F) := ∑ j ∈ range (n+1), cs j*y^j

def expectation (n : ℕ) (cs M : ℕ → F) (m : F) :=
  ∑ j ∈ range (n+1), cs j * recover M m j

theorem polynomialTransfer (S : Finset ι) (mass Z : ι → F) (m : F)
    (n : ℕ) (cs : ℕ → F) :
    avg S mass (fun i => poly n cs (Z i)) = expectation n cs (moments S mass Z m) m := by
  unfold expectation avg poly
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← transfer,avg,mul_sum]
  apply sum_congr rfl
  intro i _
  ring

#print axioms primitive
#print axioms uniform
#print axioms endpoint
#print axioms transfer
#print axioms polynomialTransfer

def lowerValue (n : ℕ) (cs ref eps : ℕ → F) (m b : F) :=
  ∑ j ∈ range (n+1), (cs j * recover ref m j -
    |cs j| * (((j:F)+1)*eps j + b*(j:F)*eps (j-1)))

private theorem absProduct (x y : F) : |x*y| = |x| * |y| := by
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · rw [abs_of_nonneg hx,abs_of_nonneg hy,abs_of_nonneg (mul_nonneg hx hy)]
  · rw [abs_of_nonneg hx,abs_of_nonpos hy,
        abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hx hy),mul_neg]
  · rw [abs_of_nonpos hx,abs_of_nonneg hy,
        abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hx hy),neg_mul]
  · rw [abs_of_nonpos hx,abs_of_nonpos hy,
        abs_of_nonneg (mul_nonneg_of_nonpos_of_nonpos hx hy),neg_mul_neg]

theorem errorBound (n : ℕ) (cs ref eps M : ℕ → F) (m b : F)
    (mb : |m| ≤ b) (err : ∀ j ≤ n, |M j - ref j| ≤ eps j) :
    lowerValue n cs ref eps m b ≤ expectation n cs M m := by
  apply sum_le_sum
  intro j hj
  have h := err j (by simp at hj; omega)
  have p := err (j-1) (by simp at hj; omega)
  have t : 0 ≤ (j:F) := Nat.cast_nonneg _
  have u := mul_le_mul_of_nonneg_left h (show (0:F) ≤ j+1 by positivity)
  have v := mul_le_mul_of_nonneg_left
    (mul_le_mul mb p (abs_nonneg _) ((abs_nonneg _).trans mb)) t
  have delta : |recover M m j - recover ref m j| ≤
      ((j:F)+1)*eps j + b*(j:F)*eps (j-1) := by
    unfold recover
    rw [show ((j:F)+1)*M j - (j:F)*m*M (j-1) -
        (((j:F)+1)*ref j - (j:F)*m*ref (j-1)) =
        ((j:F)+1)*(M j-ref j) - (j:F)*(m*(M (j-1)-ref (j-1))) by ring]
    apply (abs_sub _ _).trans
    rw [absProduct,absProduct (j:F), absProduct m,
        abs_of_nonneg t,abs_of_nonneg (show (0:F) ≤ j+1 by positivity)]
    linarith only [u,v]
  have z := mul_le_mul_of_nonneg_left delta (abs_nonneg (cs j))
  rw [←absProduct] at z
  linarith only [(abs_le.mp z).1]

theorem affineMargin (n : ℕ) (cs ref eps : ℕ → F) (m b c : F)
    (bp : 0 < b) (mb : |m| ≤ b)
    (left : c < lowerValue n cs ref eps (-b) b)
    (right : c < lowerValue n cs ref eps b b) :
    c < lowerValue n cs ref eps m b := by
  have identity : 2*b*lowerValue n cs ref eps m b =
      (b-m)*lowerValue n cs ref eps (-b) b + (b+m)*lowerValue n cs ref eps b b := by
    unfold lowerValue
    rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    unfold recover
    ring
  obtain ⟨lo,hi⟩ := abs_le.mp mb
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*b by positivity)
  rw [identity]
  rcases le_or_gt 0 m with h|h
  · have a := mul_le_mul_of_nonneg_left left.le (sub_nonneg.mpr hi)
    have d := mul_lt_mul_of_pos_left right (show 0 < b+m by linarith only [bp,h])
    linarith only [a,d]
  · have a := mul_lt_mul_of_pos_left left (show 0 < b-m by linarith only [bp,h])
    have d := mul_le_mul_of_nonneg_left right.le (show 0 ≤ b+m by linarith only [lo])
    linarith only [a,d]

theorem margin (S : Finset ι) (mass Z : ι → F) (n : ℕ) (cs ref eps : ℕ → F)
    (m b c : F) (bp : 0 < b) (mb : |m| ≤ b)
    (err : ∀ j ≤ n, |moments S mass Z m j - ref j| ≤ eps j)
    (left : c < lowerValue n cs ref eps (-b) b)
    (right : c < lowerValue n cs ref eps b b) :
    c < avg S mass (fun i => poly n cs (Z i)) := by
  rw [polynomialTransfer S mass Z m]
  exact (affineMargin n cs ref eps m b c bp mb left right).trans_le
    (errorBound n cs ref eps (moments S mass Z m) m b mb err)

#print axioms errorBound
#print axioms affineMargin
#print axioms margin
end TailDrop
