import Fives
open OPAC016 Finset
namespace OddLocal
set_option maxHeartbeats 1000000

/-- The raw odd rectangle has top four entries 1,a,b,c in reversed order. -/
structure Tail (h : ZSeq) (d a b c : ℤ) : Prop where
  size : 3 ≤ d
  supp : Supported h d
  last : h d = 1
  first : h (d-1) = a
  next : h (d-2) = b
  third : h (d-3) = c
  except : a*a ≤ b
  slack : c + 2*(b-a*a) ≤ a*b
  lc : ∀ i, i ≤ d-2 → h (i-1)*h (i+1) ≤ h i*h i

variable {h : ZSeq} {d a b c : ℤ}

theorem Tail.nn (e : Tail h d a b c) (x : ℤ) : 0 ≤ h x := by
  by_cases q : 0 ≤ x ∧ x ≤ d
  · exact ((e.supp _).1 q).le
  rw [(e.supp x).2 (by omega)]

theorem Tail.inner (e : Tail h d a b c) (x y u v : ℤ) (yd : y < d) (xu : x ≤ u)
    (uy : u ≤ y) (eq : x+y=u+v) : h x*h y ≤ h u*h v := by
  rcases xu.eq_or_lt with z|z
  · rw [z,show y=v by omega]
  rcases uy.eq_or_lt with t|t
  · rw [t,show x=v by omega,mul_comm]
  have q := (cutTP h d e.supp e.lc).2 0 (u-x) u y (by omega) t
  rw [show u-(u-x)=x by omega,show y-(u-x)=v by omega,sub_zero,sub_zero] at q
  simpa only [cut,if_pos yd,if_pos (show x<d by omega),if_pos (show u<d by omega),
      if_pos (show v<d by omega)] using q

theorem Tail.growth (e : Tail h d a b c) (x : ℤ) (hx : x ≤ d-3) :
    h x ≤ a*h (x+1) := by
  have sz := e.size
  have q := e.inner x (d-2) (x+1) (d-3) (by omega) (by omega) (by omega) (by omega)
  have s := e.slack
  have r := e.except
  have j := mul_le_mul_of_nonneg_left (show c ≤ a*b by omega) (e.nn (x+1))
  apply le_of_mul_le_mul_right _ ((e.supp (d-2)).1 (by omega))
  rw [e.next,e.third] at q
  rw [e.next]
  linarith only [q,j]

theorem Tail.onlyValley (e : Tail h d a b c) (i j u v : ℤ) (ij : i<j) (uv : u<v)
    (bad : h (i-u)*h (j-v)<h (i-v)*h (j-u)) :
    v=u+1 ∧ i=u+d-1 ∧ j=u+d := by
  have eq : j-u=d := by
    by_cases z : j-u<d
    · exact False.elim (not_lt_of_ge (e.inner (i-v) (j-u) (i-u) (j-v) z
        (by omega) (by omega) (by omega)) bad)
    by_contra y
    rw [(e.supp (j-u)).2 (by omega),mul_zero] at bad
    exact (not_lt_of_ge (mul_nonneg (e.nn _) (e.nn _))) bad
  by_cases low : i-v ≤ d-3
  · have step := e.inner (i-v+1) (d-1) (i-u) (j-v)
      (by omega) (by omega) (by omega) (by omega)
    rw [e.first,mul_comm] at step
    rw [eq,e.last,mul_one] at bad
    exact False.elim (not_lt_of_ge ((e.growth _ low).trans step) bad)
  omega

theorem Tail.cost (e : Tail h d a b c) (S : Finset ℤ) (f : ZSeq)
    (full : ∀ i, diff f i ≠ 0 → i ∈ S) (p : ℤ)
    (before : 0 ≤ diff f (p-1)) (after : ∀ k, p < k → diff f k ≤ 0) :
    (b-a*a)*diff f (p+1)+(c-a*b)*diff f (p+2) ≤
    conv S h (diff f) (p+d-1) - a*conv S h (diff f) (p+d) := by
  rw [←FiveLocal.weight S f full (p+1),←FiveLocal.weight S f full (p+2)]
  unfold conv
  rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib,←sum_sub_distrib]
  apply sum_le_sum
  intro k _
  unfold FiveLocal.spot
  by_cases l : k < p-1
  · rw [(e.supp (p+d-1-k)).2 (by omega),(e.supp (p+d-k)).2 (by omega)]
    split_ifs <;> simp_all only [mul_zero,zero_mul,sub_zero,add_zero] <;> omega
  by_cases r : p+2 < k
  · have z := e.growth (p+d-1-k) (by omega)
    rw [show p+d-1-k+1=p+d-k by omega] at z
    have j := mul_le_mul_of_nonpos_right z (after k (by omega))
    rw [mul_assoc] at j
    simp only [if_neg (show p+1≠k by omega),if_neg (show p+2≠k by omega),mul_zero,add_zero]
    omega
  rcases show k=p-1 ∨ k=p ∨ k=p+1 ∨ k=p+2 by omega with z|z|z|z <;> subst k
  · rw [show p+d-1-(p-1)=d by omega,e.last,(e.supp (p+d-(p-1))).2 (by omega)]
    simp only [if_neg (show p+1≠p-1 by omega),if_neg (show p+2≠p-1 by omega),
      mul_zero,zero_mul,one_mul,add_zero,sub_zero]
    exact before
  · rw [show p+d-1-p=d-1 by omega,show p+d-p=d by omega,e.last,e.first]
    simp only [if_neg (show p+1≠p by omega),if_neg (show p+2≠p by omega)]
    ring_nf
    exact le_rfl
  · rw [show p+d-1-(p+1)=d-2 by omega,show p+d-(p+1)=d-1 by omega,e.first,e.next]
    simp only [ite_true,eq_self_iff_true,if_neg (show p+2≠p+1 by omega)]
    exact le_of_eq (by ring)
  · rw [show p+d-1-(p+2)=d-3 by omega,show p+d-(p+2)=d-2 by omega,e.next,e.third]
    simp only [ite_true,eq_self_iff_true,if_neg (show p+1≠p+2 by omega)]
    exact le_of_eq (by ring)

def PeakTest (f : ZSeq) : Prop :=
  ∀ p, 0 < diff f p → diff f (p+1) < 0 →
    f p ≤ 2*f (p+1) ∧ f p*f (p+2) ≤ f (p+1)*f (p+1)

theorem slope (P R V : ℤ) (hr : R<P) (a : P ≤ 2*R) (b : P*V ≤ R*R) :
    P-R ≤ 2*(R-V) := by
  apply le_of_mul_le_mul_left _ (show 0<P by omega)
  have c := mul_nonneg (show 0 ≤ P-R by omega) (show 0 ≤ 2*R-P by omega)
  linarith only [b,c]

theorem addOdd (e : Tail h d a b c) (S : Finset ℤ) (f : ZSeq)
    (full : ∀ i, diff f i ≠ 0 → i ∈ S) (turn : Turn (diff f))
    (tests : PeakTest f) : Turn (conv S h (diff f)) := by
  intro i j ij fall
  by_contra! rise
  obtain ⟨p,v,pv,hp,hv,bad⟩ := locate S _ _ e.nn turn i j ij fall rise
  obtain ⟨rfl,rfl,rfl⟩ := e.onlyValley i j p v ij pv bad
  have after : ∀ k, p < k → diff f k ≤ 0 := by
    intro k hk
    rcases show k=p+1 ∨ p+1<k by omega with z|z
    · rw [z]; exact hv.le
    exact turn _ _ z hv
  have before : 0 ≤ diff f (p-1) := by
    by_contra! z
    exact (not_lt_of_ge (turn (p-1) p (by omega) z)) hp
  have q := e.cost S f full p before after
  obtain ⟨m,n⟩ := tests p hp hv
  have v : 2*diff f (p+2) ≤ diff f (p+1) := by
    unfold diff at hv ⊢
    rw [show p+1-1=p by omega] at hv
    rw [show p+2-1=p+1 by omega,show p+1-1=p by omega]
    have := slope _ _ _ (by omega : f (p+1) < f p) m n
    omega
  have w := mul_le_mul_of_nonneg_left v (sub_nonneg.mpr e.except)
  have z := mul_le_mul_of_nonpos_right e.slack (after (p+2) (by omega))
  have ha := e.nn (d-1)
  rw [e.first] at ha
  have j := mul_nonneg ha rise.le
  linarith only [q,w,z,j,fall]

#print axioms Tail.onlyValley
#print axioms Tail.cost
#print axioms slope
#print axioms addOdd
end OddLocal

namespace OddLocal
open OPAC016

theorem fromR (m : ZSeq) (d a b c : ℤ) (hd : 3 ≤ d) (ha : 6 ≤ a)
    (supp : Supported m (d-1)) (R : ∀ i, i ≤ d-3 → m (i-1)*m (i+1) ≤ m i*m i)
    (last : smooth m d=1) (first : smooth m (d-1)=a) (next : smooth m (d-2)=b)
    (third : smooth m (d-3)=c)
    (h2 : 7*a*a-5*a-2 ≤ 6*b ∧ 6*b ≤ 7*a*a-5*a)
    (h3 : a*(a-1) ≤ 2*(a*b-c)) : Tail (smooth m) d a b c := by
  have p := mul_nonneg (show 0≤a-6 by omega) (show 0≤a by omega)
  have e : a*a ≤ b := by linarith only [p,ha,h2.1]
  have z : c+2*(b-a*a) ≤ a*b := by linarith only [p,ha,h2.2,h3]
  refine ⟨hd,?_,last,first,next,third,e,z,?_⟩
  · intro i
    unfold smooth
    constructor
    · intro q
      by_cases lo : i=0
      · rw [(supp (i-1)).2 (by omega)]
        have := (supp i).1 (by omega)
        omega
      by_cases hi : i=d
      · rw [(supp i).2 (by omega)]
        have := (supp (i-1)).1 (by omega)
        omega
      exact add_pos ((supp i).1 (by omega)) ((supp (i-1)).1 (by omega))
    intro q
    rw [(supp i).2 (by omega),(supp (i-1)).2 (by omega),add_zero]
  intro i hi
  by_cases u : i=d-2
  · rw [u,show d-2-1=d-3 by omega,show d-2+1=d-1 by omega,third,first,next]
    have v := mul_le_mul_of_nonneg_right (show c ≤ a*b by omega) (show 0 ≤ a by omega)
    have w := mul_le_mul_of_nonneg_left e ((sq_nonneg a).trans (by simpa only [sq] using e))
    linarith only [v,w]
  have t := cutTP m (d-1) supp (by rw [show d-1-2=d-3 by omega]; exact R)
  have h := smoothLC _ t i
  unfold smooth at h ⊢
  unfold cut at h
  simp only [if_pos (show i-1 < d-1 by omega),if_pos (show i-1-1 < d-1 by omega),
    if_pos (show i+1 < d-1 by omega),if_pos (show i+1-1 < d-1 by omega),
    if_pos (show i < d-1 by omega)] at h
  exact h

#print axioms fromR
end OddLocal
