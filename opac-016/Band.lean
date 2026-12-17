import Fourier
namespace Band
variable {α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]

theorem signTransfer (l m r L R c main other scale : α)
    (hprod : L*R = l*r) (hp : 0 ≤ L) (hq : 0 ≤ R) (hc : 0 ≤ c)
    (h : main+other = c*(2*m-L-R))
    (hs : 0 < scale) (a : 3*scale ≤ 25*main) (b : -scale ≤ 10*other) :
    l*r < m*m := by
  apply Fourier.tilted l m r L R c hprod hp hq hc
  linarith

theorem endpoint (r drift mass error : α) (hr : 0 < r)
    (first : 4*r+7 ≤ 4*r*r*drift)
    (even : 100*r*r*mass ≤ 100*r*r+103*r+1800)
    (slack : 128 ≤ r) (loss : 3*r*r*error ≤ 1) :
    mass+r*error < r*drift := by
  have h1 := mul_le_mul_of_nonneg_left first hr.le
  have h2 := mul_le_mul_of_nonneg_left loss hr.le
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ r*r by exact mul_nonneg hr.le hr.le)
  linarith only [h1,h2,even,slack]

-- Each paired layer ends at the two neighbouring reflected positions.
theorem layers (a e : ℕ → ℤ) (start : a 0 = 0) (base : e 0 = 0)
    (rec : ∀ i, a (i+1) - a i = e i + e (i+1)) (k : ℕ) :
    a k = 2*(∑ j ∈ Finset.range k, e j)+e k := by
  induction k with
  | zero => simp [start,base]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have := rec k
    omega

def Unimodal (m : ℕ → ℤ) : Prop :=
  ∃ p, (∀ i, i < p → m i ≤ m (i+1)) ∧ (∀ i, p ≤ i → m (i+1) ≤ m i)

theorem oneTurn (m : ℕ → ℤ) (lo hi : ℕ) (ord : lo ≤ hi)
    (nn : ∀ i, 0 ≤ m i)
    (left : ∀ i, i < lo → m i ≤ m (i+1))
    (right : ∀ i, hi ≤ i → m (i+1) ≤ m i)
    (central : ∀ i, lo < i → i < hi → m (i-1)*m (i+1) < m i*m i) :
    Unimodal m := by
  classical
  let P := fun j => lo ≤ j ∧ m (j+1) ≤ m j
  have found : ∃ j, P j := ⟨hi, ord, right hi le_rfl⟩
  let p := Nat.find found
  have hp : P p := Nat.find_spec found
  refine ⟨p, ?_, ?_⟩
  · intro i h
    by_cases a : i < lo
    · exact left i a
    have b : ¬P i := Nat.find_min found h
    unfold P at b
    omega
  · intro i h
    induction i with
    | zero =>
      rw [show p=0 by omega] at hp
      exact hp.2
    | succ i ih =>
      by_cases q : hi ≤ i+1
      · exact right _ q
      by_cases z : p = i+1
      · rw [z] at hp
        exact hp.2
      have l := hp.1
      have d := ih (by omega)
      have f := central (i+1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at f
      by_contra! bad
      have g := mul_le_mul d bad.le (nn _) (nn _)
      exact (not_lt_of_ge g) f

theorem oddBand (m : ℕ → ℤ) (k s : ℕ)
    (nn : ∀ i, 0 ≤ m i)
    (left : ∀ i, i < k*s-1 → m i ≤ m (i+1))
    (right : ∀ i, k*s+s ≤ i → m (i+1) ≤ m i)
    (central : ∀ i, (2*k+1)*s ≤ 2*i+s → 2*i ≤ (2*k+1)*s+s →
      m (i-1)*m (i+1) < m i*m i) : Unimodal m := by
  apply oneTurn m (k*s-1) (k*s+s) (by omega) nn left right
  intro i h g
  apply central i <;> simp only [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] <;> omega
#print axioms signTransfer
#print axioms endpoint
#print axioms layers
#print axioms oneTurn
#print axioms oddBand

theorem growth (r : ℕ) (hr : 256 ≤ r) : (r+1)^22 ≤ 2*r^22 := by
  have h : 256*(r+1) ≤ 257*r := by omega
  apply le_of_mul_le_mul_left _ (show 0 < (256:ℕ)^22 by decide)
  calc
    256^22 * (r+1)^22 = (256*(r+1))^22 := (mul_pow _ _ _).symm
    _ ≤ (257*r)^22 := Nat.pow_le_pow_left h _
    _ = 257^22*r^22 := mul_pow _ _ _
    _ ≤ (256^22*2)*r^22 := Nat.mul_le_mul_right _ (by decide)
    _ = 256^22*(2*r^22) := mul_assoc _ _ _

theorem overlap (r : ℕ) (hr : 256 ≤ r) :
    (256*1024^3)^2*r^22 < 2^r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r h ih =>
    calc
      (256*1024^3)^2*(r+1)^22 ≤ (256*1024^3)^2*(2*r^22) :=
        Nat.mul_le_mul_left _ (growth r h)
      _ = ((256*1024^3)^2*r^22)*2 := by rw [mul_comm 2 (r^22), mul_assoc]
      _ < 2^r*2 := Nat.mul_lt_mul_of_pos_right ih (by decide)
      _ = 2^(r+1) := (pow_succ _ _).symm

theorem overlapAt (r s : ℕ) (hr : 256 ≤ r) (hs : s ≤ 1024*r^3) :
    (256*r^2*s^3)^2 < 2^r := by
  calc
    (256*r^2*s^3)^2 ≤ (256*r^2*(1024*r^3)^3)^2 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)) _
    _ = (256*1024^3)^2*r^22 := by ring
    _ < 2^r := overlap r hr

#print axioms growth
#print axioms overlap
#print axioms overlapAt
end Band
