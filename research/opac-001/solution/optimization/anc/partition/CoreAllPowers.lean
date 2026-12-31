import CorePsi
namespace OPAC.Core.Frozen.Euler

def low (F : Series) := ∀ u t, t<0 → F u t=0

theorem finite_low {F : Series} (h : low F) (k : Nat) : low (finite k F) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro u t a
    rw [finite];dsimp only;rw [ih u t a,ih _ _ (by omega),Int.sub_zero]

theorem power_low (m : Nat) : low (power m Psi) := by
  induction m with
  | zero => intro u t a;rw [power,Psi,ite_eq_right (by omega)]
  | succ m ih => intro u t a;exact finite_low ih t.toNat u t a

theorem stable {F : Series} (h : low F) (k : Nat) (t : Int) (v : t≤k) (u : Key) :
    finite k F u t=D F u t := by
  induction k with
  | zero =>
    rw [D,show t.toNat=0 by omega]
  | succ k ih =>
    by_cases m : t≤k
    · rw [finite];dsimp only;rw [finite_low h k u (t-2*(k+1)) (by omega),Int.sub_zero,ih m]
    · rw [D,show t.toNat=k+1 by omega]

theorem undo {F : Series} (h : low F) (k : Nat) (n : Nat)
    (a : ∀ t : Int, t≤n → PositiveAt (finite (k+1) F) t) :
    ∀ t : Int, t≤n → PositiveAt (finite k F) t := by
  intro t q
  suffices b : ∀ y : Nat, ∀ t : Int, t≤n → t≤y-1 → PositiveAt (finite k F) t by
    exact b (n+1) t q (by omega)
  intro y
  induction y with
  | zero =>
    intro s _ e j
    exact ⟨fun _ => 0,fun i => by rw [finite_low h k _ _ (by omega)];rfl⟩
  | succ y ih =>
    intro s v r j
    obtain ⟨c,d⟩ := a s v j
    obtain ⟨b,f⟩ := ih (s-2*(k+1)) (by omega) (by omega) j
    refine ⟨fun i => c i+b i,fun i => ?_⟩
    have z := d i
    rw [finite] at z;dsimp only at z
    rw [f] at z
    dsimp only;omega

theorem reverseD {F : Series} (h : low F) (v : IntervalPositive (D F)) :
    IntervalPositive F := by
  intro t
  have b (n : Nat) : ∀ k : Nat, (∀ s : Int, s≤n → PositiveAt (finite k F) s) →
      ∀ s : Int, s≤n → PositiveAt F s := by
    intro k
    induction k with
    | zero => exact fun a => a
    | succ k ih => exact fun a => ih (undo h k n a)
  apply b t.toNat t.toNat _ t (by omega)
  intro s e j
  obtain ⟨c,d⟩ := v s j
  exact ⟨c,fun i => (stable h _ _ e _).trans (d i)⟩

theorem descend (m n : Nat) (h : m≤n) (a : IntervalPositive (power n Psi)) :
    IntervalPositive (power m Psi) := by
  induction n with
  | zero => rw [show m=0 by omega];exact a
  | succ n ih =>
    by_cases e : m=n+1
    · rw [e];exact a
    · exact ih (by omega) (reverseD (power_low n) a)

/-- For every nonnegative exponent, the coefficientwise quotient of
D(q)^m Psi by [5] has nonnegative integral coefficients exactly up to nine. -/
theorem sharp (m : Nat) : IntervalPositive (power m Psi) ↔ m≤9 := by
  constructor
  · intro a
    by_cases e : m≤9
    · exact e
    have f : number (fun _ => true)=10 := by decide
    have g := (maskBound (fun _ => true)).mp (descend _ _ (by omega) a)
    omega
  · intro b
    have e : number (except 0)=9 := by decide
    exact descend m _ (by omega) ((maskBound (except 0)).mpr (by omega))

/-- The quotient in each q-degree is literally a finite Laurent
polynomial in the two remaining variables. Its monomials are listed
with repetition at the starts of their five-term intervals. -/
def FinitePositive (F : Series) := ∀ t : Int, ∃ starts : List Key, ∀ u,
    F u t=((intervals starts).count u:Int)

theorem finite_mask (m : Mask) (h : number m≤9) :
    FinitePositive (power (number m) Psi) := by
  rw [product]
  have v := (positive_iff _).mp ((sharpCoefficient m).mpr h)
  intro t
  by_cases k : 0<t
  · obtain ⟨s,e⟩ := v (5*t-1).toNat (by omega)
    exact ⟨s,fun u => by rw [joint,catalog,ite_eq_left k,e.count_eq u]⟩
  · exact ⟨[],fun u => by simp [joint,catalog,k,intervals]⟩

theorem polynomialSharp (m : Nat) : FinitePositive (power m Psi) ↔ m≤9 := by
  constructor
  · intro h
    apply (sharp m).mp
    intro t j
    obtain ⟨s,e⟩ := h t
    exact ⟨fun i => s.count (j,i),fun i => by rw [e,convolution]⟩
  · intro h
    let r := fun i => decide (i<m)
    have e : number r=m := by
      unfold r
      have : m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ m=7 ∨ m=8 ∨ m=9 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have v := finite_mask r (by omega)
    rwa [e] at v

#print axioms reverseD
#print axioms sharp
#print axioms polynomialSharp
end OPAC.Core.Frozen.Euler
