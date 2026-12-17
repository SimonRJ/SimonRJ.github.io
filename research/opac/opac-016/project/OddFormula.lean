import OddWeights

/-! Exact symmetry and derivative of the odd divisor sum. -/
namespace OddEstimate
open Finset OddLayers
set_option maxHeartbeats 1000000

/-- Coefficients of (1+x^d)^(r/d) for d dividing r. -/
def dil (r d j : ℕ) : ℤ :=
  if d ∣ j then (r/d).choose (j/d) else 0

theorem dilSym (r d j : ℕ) (dj : d ∣ r) (dp : 0 < d) (hj : j ≤ r) :
    dil r d (r-j) = dil r d j := by
  by_cases b : d ∣ j
  · have u : (r-j)/d = r/d - j/d := by
      apply Nat.mul_left_cancel dp
      rw [Nat.mul_div_cancel' (Nat.dvd_sub dj b),Nat.mul_sub,
        Nat.mul_div_cancel' dj,Nat.mul_div_cancel' b]
    unfold dil
    rw [if_pos (Nat.dvd_sub dj b),if_pos b,u,Nat.choose_symm (Nat.div_le_div_right hj)]
  · have v : ¬d ∣ r-j := fun dv => b (by
      have := Nat.dvd_sub dj dv
      rwa [Nat.sub_sub_self hj] at this)
    simp [dil,b,v]

theorem dilStep (d n k : ℕ) (dp : 0 < d) (od : Odd d) :
    let j := d*(k+1)-1
    ((j:ℤ)+1)*(-1:ℤ)^j * dil (d*(n+1)) d (j+1) =
    (d:ℤ)*(n+1) * ((-1:ℤ)^k * (n.choose k : ℤ)) := by
  intro j
  have e : j+1=d*(k+1) := Nat.sub_add_cancel (Nat.mul_pos dp (by omega))
  have sign : (-1:ℤ)^j = (-1:ℤ)^k := by
    have v : (-1:ℤ)^(j+1) = (-1:ℤ)^(k+1) := by rw [e,pow_mul,od.neg_one_pow]
    rw [pow_succ,pow_succ,mul_neg_one,mul_neg_one] at v
    omega
  have e' : (j:ℤ)+1=(d:ℤ)*(k+1) := by exact_mod_cast e
  have t : ((n:ℤ)+1)*(n.choose k:ℤ) = ((n+1).choose (k+1):ℤ)*(k+1) := by
    exact_mod_cast Nat.succ_mul_choose_eq n k
  unfold dil
  rw [e',e,sign,if_pos (dvd_mul_right _ _),Nat.mul_div_cancel_left _ dp,Nat.mul_div_cancel_left _ dp]
  have m := congrArg (fun x : ℤ => (d:ℤ)*(-1:ℤ)^k*x) t
  dsimp only at m
  linarith only [m]

theorem dilDerivative (r d : ℕ) (hr : 0 < r) (dv : d ∣ r) (dp : 0 < d) (od : Odd d) :
    derivAtMinusOne r (dil r d) = if d=r then (r:ℤ) else 0 := by
  obtain ⟨m,rfl⟩ := dv
  cases m with
  | zero => simp at hr
  | succ n =>
    let N := d*(n+1)
    let f (j : ℕ) := ((j:ℤ)+1)*(-1:ℤ)^j * dil N d (j+1)
    have rem : (∑ j ∈ range N, f j) = ∑ j ∈ (range N).filter (fun j => d ∣ j+1), f j := by
      rw [sum_filter]
      apply sum_congr rfl
      intro j _
      by_cases h : d ∣ j+1 <;> simp [f,dil,h]
    have bij : (∑ k ∈ range (n+1), (d:ℤ)*(n+1) * ((-1:ℤ)^k * (n.choose k:ℤ))) =
        ∑ j ∈ (range N).filter (fun j => d ∣ j+1), f j := by
      apply sum_bij (fun k _ => d*(k+1)-1)
      · intro k hk
        have h := mem_range.mp hk
        have h₁ := Nat.mul_le_mul_left d (show k+1 ≤ n+1 by omega)
        have h₂ := Nat.mul_pos dp (show 0<k+1 by omega)
        simp only [N,mem_filter,mem_range,Nat.sub_add_cancel h₂]
        exact ⟨by omega,dvd_mul_right _ _⟩
      · intro k _ l _ eq
        have h := Nat.mul_pos dp (show 0<k+1 by omega)
        have g := Nat.mul_pos dp (show 0<l+1 by omega)
        have : k+1=l+1 := Nat.mul_left_cancel dp (by omega)
        omega
      · intro j hj
        simp only [mem_filter,mem_range,N] at hj
        obtain ⟨u,hu⟩ := hj.2
        cases u with
        | zero => simp at hu
        | succ k =>
          have h : k+1 ≤ n+1 := Nat.le_of_mul_le_mul_left (show d*(k+1) ≤ d*(n+1) by omega) dp
          exact ⟨k, mem_range.mpr (by omega),by omega⟩
      · intro k _
        exact (dilStep d n k dp od).symm
    have alt : (∑ k ∈ range (n+1), (-1:ℤ)^k * n.choose k) = (0:ℤ)^n := by
      simpa using (add_pow (-1:ℤ) 1 n).symm
    change (∑ j ∈ range N, f j) = _
    rw [rem,←bij,←mul_sum,alt]
    by_cases z : n=0
    · simp [z]
    have nz : d ≠ d*(n+1) := by
      have v := Nat.mul_pos dp (show 0<n by omega)
      rw [Nat.mul_add,mul_one];omega
    rw [if_neg nz,zero_pow z,mul_zero]

#print axioms dilSym
#print axioms dilDerivative
end OddEstimate

namespace OddEstimate
open Finset OddLayers
set_option maxHeartbeats 1000000

/-- The elementary data used about the signs in the divisor formula. -/
structure Data (r : ℕ) (D : Finset ℕ) (sign : ℕ → ℤ) : Prop where
  one : 1 ∈ D
  monic : sign 1 = 1
  divides : ∀ d ∈ D, d ∣ r
  bound : ∀ d ∈ D, |sign d| ≤ 1
  cancel : ∑ d ∈ D, sign d = 0

def signed (r : ℕ) (D : Finset ℕ) (sign : ℕ → ℤ) (j : ℕ) : ℤ :=
  ∑ d ∈ D, sign d * dil r d j

variable {r : ℕ} {D : Finset ℕ} {sign : ℕ → ℤ}

theorem Data.reflect (h : Data r D sign) (hr : 0 < r) (j : ℕ) (hj : j ≤ r) :
    signed r D sign (r-j) = signed r D sign j := by
  unfold signed
  apply sum_congr rfl
  intro d hd
  rw [dilSym r d j (h.divides d hd) (Nat.pos_of_dvd_of_pos (h.divides d hd) hr) hj]

theorem Data.first (h : Data r D sign) :
    signed r D sign 0 = 0 := by simp [signed,dil,h.cancel]

theorem Data.odd (h : Data r D sign) (hr : r % 2 = 1) (d : ℕ) (hd : d ∈ D) :
    Odd d := by
  rw [Nat.odd_iff]
  by_contra hn
  have hx : d%2=0 := by omega
  have dr := h.divides d hd
  obtain ⟨t,ht⟩ := dr
  rw [ht,Nat.mul_mod,hx] at hr
  simp at hr

theorem Data.slope (h : Data r D sign) (hr : r%2=1) :
    derivAtMinusOne r (signed r D sign) = (r:ℤ)*(if r ∈ D then sign r else 0) := by
  have x : derivAtMinusOne r (signed r D sign) =
      ∑ d ∈ D, sign d * derivAtMinusOne r (dil r d) := by
    unfold derivAtMinusOne signed
    simp_rw [Finset.mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro d _
    apply sum_congr rfl
    intro j _
    ring
  rw [x]
  have hrp : 0 < r := by omega
  have h' : ∀ d ∈ D, sign d * derivAtMinusOne r (dil r d) = if d = r then sign d * r else 0 := by
    intro d hd
    rw [dilDerivative r d hrp (h.divides d hd)
      (Nat.pos_of_dvd_of_pos (h.divides d hd) hrp) (h.odd hr d hd),mul_ite,mul_zero]
  rw [sum_congr rfl h']
  simp [mul_ite,mul_comm]

theorem Data.restrict (h : Data r D sign) (hr : r%2=1) (a : ℕ → ℤ)
    (raw : ∀ j < r, (r:ℤ)*(a (j+1)+a j) = signed r D sign (j+1)) :
    Numerator r a r := by
  intro j hj
  refine ⟨(D.erase 1).filter (fun d => d ∣ j+1),sign,?_,?_,?_⟩
  · intro d hd
    simp only [mem_filter,mem_erase] at hd
    have u := Nat.odd_iff.mp (h.odd hr d hd.1.2)
    exact ⟨by omega,hd.2⟩
  · intro d hd
    simp only [mem_filter,mem_erase] at hd
    exact h.bound d hd.1.2
  · rw [raw j hj]
    unfold signed Exterior.colourNumerator
    rw [←add_sum_erase _ _ h.one,h.monic]
    simp [dil,mul_ite,sum_filter]

/-- The coefficient identity for a raw row gives the hook derivative. -/
theorem Data.hookSlope (h : Data r D sign) (hr : r%2=1) (a : ℕ → ℤ)
    (raw : ∀ j < r, (r:ℤ)*(a (j+1)+a j) = signed r D sign (j+1)) :
    let f := fun j => a j + a (j-1);
    -1 ≤ derivAtMinusOne r f ∧ derivAtMinusOne r f ≤ 1 := by
  intro f
  have id : (r:ℤ)*derivAtMinusOne r f = derivAtMinusOne r (signed r D sign) := by
    unfold derivAtMinusOne
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [←raw j (mem_range.mp hj)]
    unfold f
    rw [Nat.add_sub_cancel]
    ring
  rw [h.slope hr] at id
  rw [Int.eq_of_mul_eq_mul_left (by omega : (r:ℤ)≠0) id]
  split
  · exact abs_le.mp (h.bound _ ‹_›)
  · omega

theorem Data.symmetry (h : Data r D sign) (k : ℕ) (hr : r = 2*k+1)
    (a : ℕ → ℤ) (start : a 0 = 0) (endpoint : a r = 0)
    (raw : ∀ j < r, (r:ℤ)*(a (j+1)+a j) = signed r D sign (j+1)) :
    ∀ j ≤ 2*k, a (2*k-j) = a j := by
  intro j hj
  have rr : (r:ℤ) ≠ 0 := by omega
  induction j with
  | zero =>
    have p := raw (2*k) (by omega)
    have q := h.reflect (by omega : 0 < r) 0 (by omega)
    rw [Nat.sub_zero,h.first] at q
    rw [←hr,q,endpoint,zero_add] at p
    rw [Nat.sub_zero,start]
    exact Int.eq_of_mul_eq_mul_left rr (p.trans (mul_zero _).symm)
  | succ j ih =>
    have p := raw (2*k-(j+1)) (by omega)
    have q := h.reflect (by omega : 0 < r) (j+1) (by omega)
    rw [show 2*k-(j+1)+1=r-(j+1) by omega,q,←raw j (by omega),
      show r-(j+1)=2*k-j by omega,ih (by omega)] at p
    have := Int.eq_of_mul_eq_mul_left rr p
    omega

theorem Data.layers (h : Data r D sign) (k : ℕ) (hr : r = 2*k+1) (hk : 8 ≤ k)
    (a : ℕ → ℤ) (start : a 0 = 0) (outside : ∀ j, 2*k < j → a j = 0)
    (raw : ∀ j < r, (r:ℤ)*(a (j+1)+a j) = signed r D sign (j+1)) :
    Bag k a ∨ ∃ (v : ℕ → ℤ) (l : ℕ), Bag k v ∧
      (evenDeg l = k ∨ evenDeg l = k+1) ∧ a = fun j => v j + seg l l j := by
  subst r
  have sym := h.symmetry k rfl a start (outside _ (by omega)) raw
  refine fromFormula k hk a (fun j => a j+a (j-1)) start sym outside
    (fun j _ => by simp) ?_ (h.hookSlope (by omega) a raw)
  exact fun j hj => h.restrict (by omega) a raw j (by omega)

#print axioms Data.slope
#print axioms Data.symmetry
#print axioms Data.layers
end OddEstimate
