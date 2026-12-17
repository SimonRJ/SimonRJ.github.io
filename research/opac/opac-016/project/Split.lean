import Plateau

/-! Extended rows are zero on negative indices. The convolution only needs a
finite summation window at each degree. The two peak assumptions concern
weak descent to the right, so ties of the maximum are allowed. -/
namespace Split
open OPAC016 Finset
set_option maxHeartbeats 1200000

def product (f g : ZSeq) : ZSeq := fun x => conv (window (-1) x) f g x

theorem join (f : ZSeq) (l b x : ℤ) (lb : l ≤ b) (bx : b ≤ x) :
    ∑ j ∈ window l x, f j =
      (∑ j ∈ window l b, f j) + ∑ j ∈ window b x, f j := by
  have u : window l x = window l b ∪ window b x := by
    ext j
    simp only [mem_window,mem_union]
    omega
  have d : Disjoint (window l b) (window b x) := by
    rw [disjoint_left]
    intro j h k
    rw [mem_window] at h k
    omega
  rw [u,sum_union d]

theorem base (f g : ZSeq) (x a b : ℤ) (ha : -1 ≤ a) (hb : 0 ≤ b) (hx : x = a+b+1) :
    product f g x = conv (window (-1) a) g f x + conv (window (-1) b) f g x := by
  unfold product conv
  rw [join (fun j => f (x-j)*g j) (-1) b x (by omega) (by omega),add_comm]
  congr 1
  refine sum_bij' (fun j _ => x-j) (fun i _ => x-i) ?_ ?_ ?_ ?_ ?_
  · intro j h
    rw [mem_window] at h ⊢
    dsimp only
    omega
  · intro i h
    rw [mem_window] at h ⊢
    dsimp only
    omega
  · intro j _; dsimp only; omega
  · intro i _; dsimp only; omega
  · intro j _; dsimp only; rw [show x-(x-j)=j by omega,mul_comm]

theorem identity (f g : ZSeq) (x a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : x = a+b+1) :
    diff (product f g) x =
    f a*g b + conv (window (-1) a) (diff g) f x + conv (window (-1) b) (diff f) g x := by
  have p := base f g x a b (by omega) hb hx
  have q := base f g (x-1) (a-1) b (by omega) hb (by omega)
  have first : conv (window (-1) a) g f (x-1) =
      f a*g b + conv (window (-1) (a-1)) g f (x-1) := by
    unfold conv
    have w : window (-1) a = insert a (window (-1) (a-1)) := by
      ext j
      simp only [mem_insert, mem_window]
      omega
    rw [w, sum_insert (by rw [mem_window]; omega),show x-1-a=b by omega,mul_comm (g b)]
  have sub (h k : ZSeq) (t : ℤ) :
      conv (window (-1) t) (diff h) k x =
        conv (window (-1) t) h k x - conv (window (-1) t) h k (x-1) := by
    unfold conv diff
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [sub_mul, show x-i-1=x-1-i by omega]
  rw [sub,sub]
  unfold diff
  rw [p,q]
  omega

def Falls (f : ZSeq) (p : ℤ) : Prop := ∀ i j, p ≤ i → i ≤ j → f j ≤ f i

theorem half (f g : ZSeq) (x a b p q : ℤ) (hp : 0 ≤ p) (pa : p ≤ a) (qb : q ≤ b)
    (hx : x = a+b+1) (nn : ∀ i, 0 ≤ f i) (hf : Falls f p) (hg : Falls g q) :
    conv (window (-1) a) (diff g) f x ≤ f a*(g (x-p)-g b) := by
  let h := fun i => diff g (x-i)*f i
  have low : ∑ i ∈ window (-1) (p-1), h i ≤ 0 := by
    apply sum_nonpos
    intro i hi
    rw [mem_window] at hi
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hg _ _ (by omega) (by omega))) (nn i)
  let A := fun i => -g (x-1-i)*f a
  have high : ∑ i ∈ window (p-1) a, h i ≤ ∑ i ∈ window (p-1) a, diff A i := by
    apply sum_le_sum
    intro i hi
    rw [mem_window] at hi
    have v : diff g (x-i) ≤ 0 := sub_nonpos.mpr (hg _ _ (by omega) (by omega))
    apply (mul_le_mul_of_nonpos_left (hf i a (by omega) hi.2) v).trans_eq
    unfold A diff
    dsimp only
    rw [show x-1-(i-1)=x-i by omega,show x-1-i=x-i-1 by omega]
    ring
  rw [telescope A _ _ (by omega)] at high
  unfold conv
  rw [join h (-1) (p-1) a (by omega) (by omega)]
  dsimp only [A] at high
  rw [show x-1-a=b by omega,show x-1-(p-1)=x-p by omega] at high
  linarith only [low,high]

theorem upper (f g : ZSeq) (x a b p q : ℤ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (pa : p ≤ a) (qb : q ≤ b) (hx : x = a+b+1)
    (nf : ∀ i, 0 ≤ f i) (ng : ∀ j, 0 ≤ g j) (hf : Falls f p) (hg : Falls g q) :
    diff (product f g) x ≤ f a*g (x-p)+f (x-q)*g b-f a*g b := by
  have u := half f g x a b p q hp pa qb hx nf hf hg
  have v := half g f x b a q p hq qb pa (by omega) ng hg hf
  rw [identity f g x a b (by omega) (by omega) hx]
  linarith only [u,v]

theorem no_rise (f g : ZSeq) (x a b p q : ℤ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (pa : p ≤ a) (qb : q ≤ b) (hx : x = a+b+1)
    (nf : ∀ i, 0 ≤ f i) (ng : ∀ j, 0 ≤ g j) (hf : Falls f p) (hg : Falls g q)
    (left : 2*g (x-p) ≤ g b) (right : 2*f (x-q) ≤ f a) :
    diff (product f g) x ≤ 0 := by
  have u := upper f g x a b p q hp hq pa qb hx nf ng hf hg
  have z := mul_le_mul_of_nonneg_left left (nf a)
  have w := mul_le_mul_of_nonneg_right right (ng b)
  linarith only [u,z,w]

#print axioms identity
#print axioms half
#print axioms upper
#print axioms no_rise
end Split
