import DissectDivide
import DissectResult
namespace OPAC.Dissect
noncomputable section
open Classical Lattice
set_option maxHeartbeats 0
set_option maxRecDepth 50000
variable {X Y : Type}

theorem genRegular {P : X → Prop} {w : X → Int} (s : X → Int)
    (hp : properS P w) : regular (gen P w s) := by
  intro n hn
  apply Classical.byContradiction
  intro h
  obtain ⟨x,hx,rfl⟩ := genSupport _ _ _ _ h
  exact Int.not_le_of_gt hn (hp.1 x hx)

theorem genFinite {P : X → Prop} {w : X → Int} (s : X → Int) (N : Int)
    (hp : properS P w) : finite (fun x => if P x then atN N (w x) (s x) else 0) := by
  apply (hp.2 N).sub
  intro x a;unfold atN at a;grind

theorem trueFinite {w : X → Int} (s : X → Int) (N : Int)
    (hp : properS (fun _ => True) w) :
    finite (fun x => atN N (w x) (s x)) := by simpa using genFinite s N hp

theorem properAdd {P : X → Prop} {Q : Y → Prop} {w : X → Int} {v : Y → Int}
    (hw : properS P w) (hv : properS Q v) :
    properS (fun a : X × Y => P a.1 ∧ Q a.2) (fun a => w a.1 + v a.2) := by
  constructor
  · intro x h;exact Int.add_nonneg (hw.1 _ h.1) (hv.1 _ h.2)
  intro N
  apply ((hw.2 N).prod (hv.2 N)).sub
  rintro ⟨x,y⟩ ⟨⟨a,b⟩,c⟩
  have := hw.1 x a;have t := hv.1 y b
  exact ⟨⟨a,by change w x+v y ≤ N at c;dsimp;omega⟩,⟨b,by change w x+v y ≤ N at c;dsimp;omega⟩⟩

theorem sigProduct (a b : Int) : sigma a*sigma b=sigma (a+b) := by
  unfold sigma;(repeat' split) <;> omega

theorem pentProper (p : Int) (h : p=5 ∨ p=7) :
    properS (fun _ : Int => True) (fun a => p*p*pent a) := by
  constructor
  · intro a _
    have := pentLower a;have := (triangleBounds a).1
    rcases h with rfl|rfl <;> dsimp <;> omega
  intro N
  refine ⟨box (N.natAbs+2),?_⟩
  rintro a ⟨_,v⟩
  have := pentLower a;have t := triangleBounds a
  rcases h with rfl|rfl <;> dsimp at v <;> exact boxSpec (by omega) (by omega)

theorem pentSquare (p : Int) (h : p=5 ∨ p=7) :
    conv (pentSeries p) (pentSeries p)= eulerSquare (p*p) := by
  unfold pentSeries
  rw [genConv _ _ _ _ _ _ (pentProper _ h) (pentProper _ h)]
  funext N
  apply extEval
  rintro ⟨a,b⟩
  simp [sigProduct,Int.mul_add]

def admissible (p h : Int) :=
  (p=5 ∧ (h=1 ∨ h=2)) ∨ (p=7 ∧ (h=2 ∨ h=4 ∨ h=6))
def rise (p h : Int) := if p<2*h then 2*p*(2*h-p) else 0
def residual (p h : Int) := if p<2*h then 2*h-p else 2*h
def twist (p h : Int) : Int := if p<2*h then -1 else 1

def quintW (p h : Int) (b : Bool) (m : Int) :=
  p*p*quint m b + 2*p*h*power m b + rise p h

theorem quintBound (p h : Int) (hp : admissible p h) (b : Bool) (m : Int) :
    0 ≤ quintW p h b m ∧ -m ≤ quintW p h b m + 1 ∧ m ≤ quintW p h b m + 1 := by
  have t := (triangleBounds (-m-1)).1
  have q := (triangleBounds m).1
  unfold T at q t
  by_cases v : 0≤m <;> cases b <;>
    rcases hp with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl|rfl⟩ <;>
      simp [quintW,quint,power,rise] <;> grind

theorem quintProper (p h : Int) (hp : admissible p h) (b : Bool) :
    properS (fun _ => True) (quintW p h b) := by
  refine ⟨fun a _ => (quintBound p h hp b a).1,fun n => ⟨box (n.natAbs+2),?_⟩⟩
  rintro a ⟨_,v⟩
  have := quintBound p h hp b a
  exact boxSpec (by omega) (by omega)

def axisSeries (p h : Int) : Series := fun N => product p h (N-rise p h)
def axisWeight (p h : Int) (b : Bool) (x : Pair) :=
  p*p*pent x.1 + quintW p h b x.2
def axisCoeff (x : Pair) := sigma (x.1+x.2)

theorem axisProper (p h : Int) (hp : admissible p h) (b : Bool) :
    properS (fun _ => True) (axisWeight p h b) := by
  have a : p=5 ∨ p=7 := by unfold admissible at hp;grind
  unfold axisWeight;simpa using properAdd (pentProper _ a) (quintProper _ _ hp b)

theorem axisGen (p h : Int) :
    axisSeries p h = plusS (gen (fun _ => True) (axisWeight p h false) axisCoeff)
                            (gen (fun _ => True) (axisWeight p h true) axisCoeff) := by
  funext N
  unfold axisSeries product plusS gen
  congr 1 <;> apply extEval <;> intro x <;>
    simp only [axisWeight,axisCoeff,productTerm,quintW,atN,↓reduceIte] <;> grind

theorem jProperWide (p h : Int) (hp : 0<h ∧ h<p) :
    properS (fun _ : Int => True) (jWeight p h) := by
  have bound (a : Int) : -a ≤ jWeight p h a + 1 ∧ a≤jWeight p h a + 1 ∧ 0≤jWeight p h a := by
    have sq : p*p≥1 := by
      have := Int.mul_pos (show 0<p by omega) (show 0<p by omega);omega
    have u := triangleBounds a
    have v := triangleBounds (-a)
    have b := Int.mul_nonneg (show 0≤p*p-1 by omega) u.1
    have e := Int.mul_nonneg (show 0≤p*p-1 by omega) v.1
    have t := Int.mul_pos (show 0<2*p by omega) hp.1
    have w := Int.mul_pos (show 0<2*p by omega) (show 0<p-h by omega)
    by_cases m : 0≤a
    · have := Int.mul_nonneg (Int.le_of_lt t) m
      unfold jWeight;grind
    · have := Int.mul_nonneg (Int.le_of_lt w) (show 0≤ -a by omega)
      have y : T (-a)=T a+2*a := by unfold T;grind
      rw [y] at v e;unfold jWeight;grind
  refine ⟨fun a _ => (bound a).2.2,fun n => ⟨box (n.natAbs+2),?_⟩⟩
  rintro a ⟨_,v⟩
  have := bound a
  exact boxSpec (by omega) (by omega)
