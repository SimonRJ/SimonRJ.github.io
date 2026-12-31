import TailRadix

/-! Encode a bit and the multiplicities of 1, 2 and 3, in base
n+1. After q(1+3(1+floor(log₂ n))) conversions the carry is small. -/
namespace OPAC.Tail.Radix

def counts (x : Shape) : Digits := fun i => x.count i

theorem countStep (x : Shape) (a b : Nat) :
    wt (counts (a::x)) b = wt (counts x) b + (if a≤b then a else 0) := by
  induction b with
  | zero => simp [wt,tot];omega
  | succ b ih =>
    rw [wtStep,wtStep (counts x),ih]
    by_cases e : a=b+1
    · subst a
      simp [counts,Nat.mul_add,show ¬b+1≤b by omega,Nat.add_assoc]
    · simp only [counts,List.count_cons,beq_iff_eq,ite_eq_right e,Nat.add_zero]
      split <;> split <;> omega

theorem countMass {x : Shape} {b : Nat} (h : Valid b x) :
    wt (counts x) b=x.sum := by
  induction x with
  | nil =>
    induction b with
    | zero => rfl
    | succ b ih =>
      rw [wtStep,ih trivial]
      simp [counts]
  | cons a x ih =>
    rw [countStep,ite_eq_left h.2.1,ih (mono h.2.2 h.2.1),List.sum_cons,Nat.add_comm]

theorem countUnique {x y : Shape} {b : Nat} (u : Valid b x) (v : Valid b y)
    (h : ∀ i, 1≤i → i≤b → counts x i=counts y i) : x=y := by
  induction x generalizing y b with
  | nil =>
    cases y with
    | nil => rfl
    | cons a z =>
      have t := h a v.1 v.2.1
      simp [counts] at t
  | cons a x ih =>
    cases y with
    | nil =>
      have t := h a u.1 u.2.1
      simp [counts] at t
    | cons c y =>
      have w := h a u.1 u.2.1
      have t := h c v.1 v.2.1
      have e : a=c := by
        by_cases l : a<c
        · have z := absent (i:=c) u.2.2 l
          simp [counts,z,show a≠c by omega] at t
        by_cases r : c<a
        · have z := absent (i:=a) v.2.2 r
          simp [counts,z,show c≠a by omega] at w
        omega
      subst c
      apply congrArg (List.cons a)
      apply ih u.2.2 v.2.2
      intro i r s
      have z := h i r (Nat.le_trans s u.2.1)
      simp only [counts,List.count_cons,Nat.add_right_cancel_iff] at z
      exact z

def seed (n b : Nat) (d : Digits) :=
  (n+1)*((n+1)*((n+1)*b+d 1)+d 2)+d 3

theorem seedBound {n b : Nat} {d : Digits} (u : b≤1) (h : ∀ i, d i≤n) :
    seed n b d≤2*(n+1)^3 := by
  have step (a v j : Nat) (e : a<v) : (n+1)*a+d j < v*(n+1) := by
    have t := Nat.mul_le_mul_left (n+1) e
    rw [Nat.mul_succ] at t
    rw [Nat.mul_comm v]
    have := h j
    omega
  have z := step _ _ 3 (step _ _ 2 (step b 2 1 (by omega)))
  rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_one,← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.le_of_lt z

theorem seedInv {n b c : Nat} {d e : Digits}
    (u : ∀ i, d i≤n) (v : ∀ i, e i≤n) (h : seed n b d=seed n c e) :
    b=c ∧ ∀ i, 1≤i → i≤3 → d i=e i := by
  have a (i : Nat) : d i<n+1 := Nat.lt_succ_of_le (u i)
  have z (i : Nat) : e i<n+1 := Nat.lt_succ_of_le (v i)
  obtain ⟨g,r⟩ := radixEq (a 3) (z 3) h
  obtain ⟨f,s⟩ := radixEq (a 2) (z 2) g
  obtain ⟨t,l⟩ := radixEq (a 1) (z 1) f
  refine ⟨t,?_⟩
  intro i p q
  rcases show i=1 ∨ i=2 ∨ i=3 by omega with rfl|rfl|rfl <;> assumption

theorem doubles {q : Nat} (p : 0<q) : q^q*2≤(q+1)^q := by
  have aux (r : Nat) : q^r*(q+r)≤(q+1)^r*q := by
    induction r with
    | zero => simp
    | succ r ih =>
      have v := Nat.mul_le_mul_right (q+1) ih
      rw [Nat.pow_succ,Nat.pow_succ]
      grind
  apply Nat.le_of_mul_le_mul_right _ p
  have v := aux q
  rw [← Nat.two_mul,← Nat.mul_assoc] at v
  exact v

def rounds (n q : Nat) := q*(1+(n.log2+1)*3)

theorem contracts {n q c : Nat} (p : 0<q) (h : c≤2*(n+1)^3) :
    q^rounds n q*c≤(q+1)^rounds n q := by
  let j := 1+(n.log2+1)*3
  have u := Nat.pow_le_pow_left (doubles p) j
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at u
  apply Nat.le_trans _ u
  apply Nat.mul_le_mul_left
  apply Nat.le_trans h
  rw [show j=1+(n.log2+1)*3 from rfl,Nat.pow_add,Nat.pow_one,Nat.pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_log2_self 3)

#print axioms countUnique
#print axioms countMass
#print axioms seedInv
#print axioms contracts
end OPAC.Tail.Radix
