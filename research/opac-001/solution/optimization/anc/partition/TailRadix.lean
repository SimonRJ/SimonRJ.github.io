import TailThird

/-! A reversible conversion for a carry c and multiplicity x.
Switch the two radices q and q+1 on the pair of residues. The new
multiplicity is at most x + x/q + 1, while the carry contracts. -/
namespace OPAC.Tail.Radix

def joint (q c x : Nat) := (q+1)*(x%q)+c%(q+1)
def carry (q c x : Nat) := q*(c/(q+1))+(joint q c x)%q
def digit (q c x : Nat) := (q+1)*(x/q)+(joint q c x)/q

theorem divBound {q : Nat} (p : 0<q) (c x : Nat) : joint q c x/q≤x%q+1 := by
  have u := Nat.mod_lt x p
  have v := Nat.mod_lt c (by omega : 0<q+1)
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul p,joint,Nat.add_mul,Nat.one_mul,Nat.succ_mul,Nat.add_mul,Nat.one_mul,
    Nat.mul_comm (x%q)]
  omega

theorem digitBound {q : Nat} (p : 0<q) (c x : Nat) :
    q*digit q c x ≤ (q+1)*x+q := by
  have u := divBound p c x
  have v := Nat.div_add_mod x q
  have w : digit q c x ≤ x+x/q+1 := by
    rw [digit,Nat.add_mul,Nat.one_mul]
    omega
  have y := Nat.mul_le_mul_left q w
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at y
  rw [Nat.add_mul,Nat.one_mul]
  omega

theorem carryBound {q : Nat} (p : 0<q) (c x : Nat) :
    (q+1)*carry q c x ≤ q*c+(q+1)*q := by
  have u := Nat.mul_le_mul_left q (Nat.mul_div_le c (q+1))
  have v := Nat.mul_le_mul_left (q+1) (Nat.le_of_lt (Nat.mod_lt (joint q c x) p))
  rw [carry,Nat.mul_add,Nat.mul_left_comm (q+1) q]
  exact Nat.add_le_add u v

theorem radixEq {q a b c d : Nat} (u : c<q) (v : d<q)
    (h : q*a+c=q*b+d) : a=b ∧ c=d := by
  have t := congrArg (·%q) h
  rw [Nat.mul_add_mod,Nat.mul_add_mod,Nat.mod_eq_of_lt u,Nat.mod_eq_of_lt v] at t
  subst d
  exact ⟨Nat.eq_of_mul_eq_mul_left (by omega : 0<q) (Nat.add_right_cancel h),rfl⟩

theorem radixInv {q c x d y : Nat} (p : 0<q)
    (h : carry q c x=carry q d y) (g : digit q c x=digit q d y) :
    c=d ∧ x=y := by
  have k (z a : Nat) : joint q z a/q<q+1 := by
    have := divBound p z a
    have := Nat.mod_lt a p
    omega
  obtain ⟨u,v⟩ := radixEq (Nat.mod_lt _ p) (Nat.mod_lt _ p) h
  obtain ⟨a,b⟩ := radixEq (k c x) (k d y) g
  have e : joint q c x=joint q d y := by
    have t := Nat.div_add_mod (joint q c x) q
    rw [v,b,Nat.div_add_mod] at t
    exact t.symm
  obtain ⟨r,s⟩ := radixEq (Nat.mod_lt _ (Nat.succ_pos q)) (Nat.mod_lt _ (Nat.succ_pos q)) e
  constructor
  · have t := Nat.div_add_mod c (q+1)
    rw [u,s,Nat.div_add_mod] at t
    exact t.symm
  · have t := Nat.div_add_mod x q
    rw [a,r,Nat.div_add_mod] at t
    exact t.symm

def scan (q c : Nat) (d : Digits) : Nat → Nat
| 0 => c
| i+1 => carry q (scan q c d i) (d (i+4))

def mapped (q c : Nat) (d : Digits) (k i : Nat) :=
  if i<4 then 0 else if i≤k+3 then digit q (scan q c d (i-4)) (d i) else d i

theorem scanInv {q c a : Nat} {d e : Digits} (p : 0<q) (k : Nat)
    (h : scan q c d k=scan q a e k)
    (g : ∀ i, 4≤i → i≤k+3 → mapped q c d k i=mapped q a e k i) :
    c=a ∧ ∀ i, 4≤i → i≤k+3 → d i=e i := by
  induction k with
  | zero => exact ⟨h,fun i r s => by omega⟩
  | succ k ih =>
    have t := g (k+4) (by omega) (by omega)
    simp only [mapped,ite_eq_right (show ¬ k+4<4 by omega),
      ite_eq_left (show k+4≤k+1+3 by omega),Nat.add_sub_cancel] at t
    obtain ⟨u,v⟩ := radixInv p h t
    obtain ⟨z,j⟩ := ih u (by
      intro i r s
      have b := g i r (by omega)
      simpa only [mapped,ite_eq_left s,ite_eq_left (show i≤k+1+3 by omega)] using b)
    refine ⟨z,?_⟩
    intro i r s
    by_cases y : i=k+4
    · exact y.symm ▸ v
    · exact j i r (by omega)

theorem scanCost {q : Nat} (p : 0<q) (c : Nat) (d : Digits) (k : Nat) :
    (q+1)^k*scan q c d k ≤ q^k*c+(q+1)^k*((q+1)*q) := by
  induction k with
  | zero => simp [scan]
  | succ k ih =>
    have u := Nat.mul_le_mul_left ((q+1)^k) (carryBound p (scan q c d k) (d (k+4)))
    have v := Nat.mul_le_mul_left q ih
    rw [scan,Nat.pow_succ,Nat.pow_succ]
    grind

theorem scanBound {q : Nat} (p : 0<q) (c : Nat) (d : Digits) (k : Nat)
    (h : q^k*c≤(q+1)^k) : scan q c d k ≤ 1+(q+1)*q := by
  apply Nat.le_of_mul_le_mul_left (c:=(q+1)^k) _ (Nat.pow_pos (by omega))
  rw [Nat.mul_add,Nat.mul_one]
  exact Nat.le_trans (scanCost p c d k) (Nat.add_le_add_right h _)

theorem mappedCost {q : Nat} (p : 0<q) (c : Nat) (d : Digits) (k n : Nat) :
    q*wt (mapped q c d k) n ≤ (q+1)*wt d n + q*(min n (k+3))^2 := by
  induction n with
  | zero => simp [wt,tot]
  | succ n ih =>
    rw [wtStep,wtStep d,Nat.mul_add,Nat.mul_add (q+1)]
    by_cases b : n+1≤k+3
    · have u : q*mapped q c d k (n+1) ≤ (q+1)*d (n+1)+q := by
        rw [mapped,ite_eq_left b]
        split
        · simp
        · exact digitBound p _ _
      have v := Nat.mul_le_mul_left (n+1) u
      rw [Nat.min_eq_left (show n≤k+3 by omega)] at ih
      rw [Nat.min_eq_left b]
      grind
    · rw [mapped,ite_eq_right (by omega),ite_eq_right b,
        Nat.min_eq_right (by omega)]
      rw [Nat.min_eq_right (by omega)] at ih
      grind

#print axioms scanInv
#print axioms scanBound
#print axioms mappedCost
end OPAC.Tail.Radix
