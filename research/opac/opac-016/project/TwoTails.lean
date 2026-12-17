import GeneralEdge
/-! Two-sided version of Part XV's ratio localisation. -/
namespace TwoTails
open OPAC016

def Comp (f : ZSeq) (i j : ℤ) : Prop :=
  f (i-1)*f j ≤ f i*f (j-1)

structure Data (f : ZSeq) (d k l : ℤ) : Prop where
  supp : Supported f d
  kpos : 0 < k
  wider : k < l
  space : 2*l+1 ≤ d
  interior : ∀ i, k ≤ i → i ≤ d-k → f (i-1)*f (i+1) ≤ f i*f i
  left : ∀ i, 1 ≤ i → i ≤ k → Comp f i (l+1)
  right : ∀ j, d-k < j → j ≤ d → Comp f (d-l) j

variable {f : ZSeq} {d k l : ℤ}

theorem Data.nn (h : Data f d k l) (x : ℤ) : 0 ≤ f x := by
  by_cases a : 0 ≤ x ∧ x ≤ d
  · exact ((h.supp x).1 a).le
  rw [(h.supp x).2 (by omega)]

theorem Data.trans (h : Data f d k l) (i j r : ℤ)
    (a : Comp f i j) (b : Comp f j r) (hj : 1 ≤ j) (ht : j ≤ d) :
    Comp f i r := by
  unfold Comp at *
  apply le_of_mul_le_mul_right _ ((h.supp j).1 (by omega))
  have u := mul_le_mul_of_nonneg_right a (h.nn r)
  have v := mul_le_mul_of_nonneg_left b (h.nn i)
  linarith only [u,v]

theorem Data.inside (h : Data f d k l) (i j : ℤ)
    (lo : k ≤ i) (ij : i ≤ j) (top : j ≤ d-k+1) : Comp f i j := by
  have a : ∀ n : ℕ, i+n ≤ d-k+1 → Comp f i (i+n) := by
    intro n
    induction n with
    | zero => intro _; unfold Comp; simp [mul_comm]
    | succ n ih =>
      intro hn
      have p := h.kpos
      have q := h.interior (i+n) (by omega) (by omega)
      apply h.trans i (i+n) _ (ih (by omega)) _ (by omega) (by omega)
      unfold Comp
      rwa [show i+(n+1:ℕ)=i+n+1 by omega,show i+n+1-1=i+n by omega]
  obtain ⟨n,e⟩ : ∃ n : ℕ, j=i+n := ⟨(j-i).toNat, by omega⟩
  rw [e]
  apply a
  omega

theorem Data.across (h : Data f d k l) (i j : ℤ)
    (hi : 1 ≤ i) (hj : j ≤ d) (ij : i ≤ j)
    (upper : i+j ≤ 2*d-k-l) (lower : k+l+2 ≤ i+j) : Comp f i j := by
  have kp := h.kpos
  have w := h.wider
  have s := h.space
  by_cases x : i ≤ k
  · apply h.trans i (l+1) _ (h.left _ hi x) _ (by omega) (by omega)
    by_cases y : j ≤ d-k
    · exact h.inside _ _ (by omega) (by omega) (by omega)
    exact h.trans _ (d-l) _ (h.inside _ _ (by omega) (by omega) (by omega))
      (h.right j (by omega) hj) (by omega) (by omega)
  by_cases y : j ≤ d-k
  · exact h.inside _ _ (by omega) ij (by omega)
  exact h.trans _ (d-l) _ (h.inside _ _ (by omega) (by omega) (by omega))
    (h.right j (by omega) hj) (by omega) (by omega)

theorem Data.contract (h : Data f d k l) (n : ℕ) (x y : ℤ)
    (lo : 0 ≤ x) (hi : y ≤ d) (space : x+n ≤ y-n)
    (bot : k+l < x+y) (top : x+y < 2*d-k-l) :
    f x*f y ≤ f (x+n)*f (y-n) := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    have a := h.across (x+1) y (by omega) hi (by omega) (by omega) (by omega)
    unfold Comp at a
    rw [show x+1-1=x by omega] at a
    have b := ih (x+1) (y-1) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show x+1+n=x+(n+1:ℕ) by omega,show y-1-n=y-(n+1:ℕ) by omega] at b
    exact a.trans b

theorem Data.localize (h : Data f d k l) (a b i j : ℤ)
    (ab : a < b) (ij : i < j)
    (bad : f (i-a)*f (j-b) < f (i-b)*f (j-a)) :
    d-(k+l) ≤ i-b ∨ j-a ≤ k+l := by
  have p := mul_nonneg (h.nn (i-a)) (h.nn (j-b))
  have lo : 0 ≤ i-b := by
    by_contra! z
    rw [(h.supp _).2 (Or.inl z),zero_mul] at bad
    omega
  have hi : j-a ≤ d := by
    by_contra! z
    rw [(h.supp _).2 (Or.inr z),mul_zero] at bad
    omega
  by_contra! z
  by_cases q : i-a ≤ j-b
  · have w := h.contract (b-a).toNat (i-b) (j-a) lo hi (by omega) (by omega) (by omega)
    rw [show i-b+((b-a).toNat:ℤ)=i-a by omega,
        show j-a-((b-a).toNat:ℤ)=j-b by omega] at w
    exact (not_lt_of_ge w) bad
  have w := h.contract (j-i).toNat (i-b) (j-a) lo hi (by omega) (by omega) (by omega)
  rw [show i-b+((j-i).toNat:ℤ)=j-b by omega,
      show j-a-((j-i).toNat:ℤ)=i-a by omega,mul_comm (f (j-b))] at w
  exact (not_lt_of_ge w) bad

#print axioms Data.trans
#print axioms Data.inside
#print axioms Data.across
#print axioms Data.contract
#print axioms Data.localize
end TwoTails
