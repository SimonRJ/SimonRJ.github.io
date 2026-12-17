import GeneralEdge

namespace Localize
open OPAC016
set_option maxHeartbeats 1000000

/-- Comparisons shared by a log-concave initial segment and an arbitrary
terminal strip. The ratio bridge is stated without division. -/
structure Data (f : ZSeq) (d k l : ℤ) : Prop where
  supp : Supported f d
  kpos : 0 < k
  wider : k < l
  internal : ∀ i, 1 ≤ i → i ≤ d-k → f (i-1)*f (i+1) ≤ f i*f i
  bridge : ∀ y, d-k < y → y ≤ d → f y*f (d-l-1) ≤ f (y-1)*f (d-l)

variable {f : ZSeq} {d k l : ℤ}

theorem Data.nn (e : Data f d k l) (x : ℤ) : 0 ≤ f x := by
  by_cases t : 0 ≤ x ∧ x ≤ d
  · exact ((e.supp x).1 t).le
  rw [(e.supp x).2 (by omega)]

theorem Data.inner (e : Data f d k l) (x y u v : ℤ) (_lo : 0 ≤ x) (hi : y ≤ d-k)
    (xu : x ≤ u) (uy : u ≤ y) (eq : x+y=u+v) :
    f x*f y ≤ f u*f v := by
  have kp := e.kpos
  have s : Supported (cut f (d-k+1)) (d-k) := by
    intro i
    unfold cut
    constructor
    · intro q
      rw [if_pos (by omega)]
      exact (e.supp i).1 (by omega)
    intro q
    split
    · exact (e.supp i).2 (by omega)
    rfl
  have lc : LC (cut f (d-k+1)) := by
    intro i
    by_cases t : 1 ≤ i ∧ i < d-k
    · unfold cut
      rw [if_pos (by omega),if_pos (by omega),if_pos (by omega)]
      exact e.internal _ t.1 t.2.le
    have non : cut f (d-k+1) (i-1)=0 ∨ cut f (d-k+1) (i+1)=0 := by
      by_cases z : i<1
      · exact Or.inl ((s _).2 (by omega))
      exact Or.inr ((s _).2 (by omega))
    rcases non with w|w <;> rw [w] <;> simp only [zero_mul,mul_zero] <;> exact mul_self_nonneg _
  rcases xu.eq_or_lt with z|z
  · rw [z,show y=v by omega]
  rcases uy.eq_or_lt with t|t
  · rw [t,show x=v by omega,mul_comm]
  have q := (tp_of_lc s lc).2 0 (u-x) u y (by omega) t
  rw [show u-(u-x)=x by omega,show y-(u-x)=v by omega,sub_zero,sub_zero] at q
  simpa only [cut,if_pos (show x<d-k+1 by omega),if_pos (show y<d-k+1 by omega),
    if_pos (show u<d-k+1 by omega),if_pos (show v<d-k+1 by omega)] using q

theorem Data.step (e : Data f d k l) (x y : ℤ) (lo : 0 ≤ x) (tx : x < d-l)
    (ty : d-k < y) (hi : y ≤ d) :
    f x*f y ≤ f (x+1)*f (y-1) := by
  have kp := e.kpos
  have w := e.wider
  have a := e.inner x (d-l) (x+1) (d-l-1) lo (by omega) (by omega) (by omega) (by omega)
  have b := e.bridge y ty hi
  have p := mul_le_mul_of_nonneg_left b (e.nn x)
  have q := mul_le_mul_of_nonneg_left a (e.nn (y-1))
  apply le_of_mul_le_mul_right _ ((e.supp (d-l-1)).1 (by omega))
  linarith only [p,q]

/-- The sum x+y stays fixed while y traverses the terminal strip. -/
theorem Data.contract (e : Data f d k l) (n : ℕ) (x y : ℤ)
    (lo : 0 ≤ x) (hi : y ≤ d) (space : x+n ≤ y-n)
    (budget : x+y ≤ d-l+(d-k)) :
    f x*f y ≤ f (x+n)*f (y-n) := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    by_cases t : y ≤ d-k
    · exact e.inner _ _ _ _ lo t (by omega) (by omega) (by omega)
    have a := e.step x y lo (by omega) (by omega) hi
    have b := ih (x+1) (y-1) (by omega) (by omega) (by omega) (by omega)
    rw [show x+1+n=x+(n+1:ℕ) by omega,show y-1-n=y-(n+1:ℕ) by omega] at b
    exact a.trans b

/-- A failure is confined even to the slightly shorter strip d-k-l+1 and above. -/
theorem Data.sharp (e : Data f d k l) (a b i j : ℤ)
    (ab : a < b) (ij : i < j)
    (bad : f (i-a)*f (j-b) < f (i-b)*f (j-a)) :
    d-k-l < i-b := by
  have p := mul_nonneg (e.nn (i-a)) (e.nn (j-b))
  have lo : 0 ≤ i-b := by
    by_contra! z
    rw [(e.supp _).2 (Or.inl z),zero_mul] at bad
    omega
  have hi : j-a ≤ d := by
    by_contra! z
    rw [(e.supp _).2 (Or.inr z),mul_zero] at bad
    omega
  by_contra! z
  by_cases h : i-a ≤ j-b
  · have w := e.contract (b-a).toNat (i-b) (j-a) lo hi (by omega) (by omega)
    rw [show i-b+((b-a).toNat:ℤ)=i-a by omega,
        show j-a-((b-a).toNat:ℤ)=j-b by omega] at w
    exact (not_lt_of_ge w) bad
  have w := e.contract (j-i).toNat (i-b) (j-a) lo hi (by omega) (by omega)
  rw [show i-b+((j-i).toNat:ℤ)=j-b by omega,
      show j-a-((j-i).toNat:ℤ)=i-a by omega,mul_comm (f (j-b))] at w
  exact (not_lt_of_ge w) bad

theorem Data.localize (e : Data f d k l) (a b i j : ℤ) (ab : a < b) (ij : i < j)
    (bad : f (i-a)*f (j-b) < f (i-b)*f (j-a)) :
    d-(k+l+2) ≤ i-b := by
  have z := e.sharp _ _ _ _ ab ij bad
  omega

theorem Data.toEdge (e : Data f d k l) (c : ℤ) (w : 2*c ≤ d) (c0 : k+l-1 ≤ c)
    (out : ∀ t, d-c ≤ t → t ≤ d → ∀ j, 0 ≤ j → f (t+j) ≤ f t)
    (inward : ∀ t, d-c ≤ t → t ≤ d → ∀ j, 1 ≤ j → j ≤ d-2*c → 5*f t ≤ f (t-j)) :
    GeneralEdge.Edge f d c := by
  have a := e.kpos
  have b := e.wider
  refine ⟨w,by omega,e.supp,?_,out,inward⟩
  intro u v i j uv ij bad
  have z := e.sharp _ _ _ _ uv ij bad
  omega

#print axioms Data.inner
#print axioms Data.step
#print axioms Data.contract
#print axioms Data.sharp
#print axioms Data.localize
#print axioms Data.toEdge
end Localize
