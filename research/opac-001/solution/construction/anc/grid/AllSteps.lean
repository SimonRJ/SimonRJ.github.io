import GridCycle
namespace OPAC.Grid
variable {p n : Nat} {x : Shape}
def part (n : Nat) (x : Shape) := IsPart x ∧ x.sum=n
theorem residue (h : p=5 ∨ p=7) (v : part n x) :
    rankMod p x<p ∧ validInput p n (rankMod p x) x := by
  refine ⟨?_,v.1,v.2,?_⟩
  all_goals unfold rankMod;rcases h with rfl|rfl <;> omega

theorem effect (h : p=5 ∨ p=7) (c : EqualTotals p n) (v : part n x) (k : Nat) :
    let y:=jump p n k x
    part n y ∧ rankMod p y=(rankMod p x+k)%p ∧
    pull p n (DP.table p n) (rankMod p y) y=pull p n (DP.table p n) (rankMod p x) x := by
  obtain ⟨l,u⟩ := residue h v
  have a := (toZero h c l u).1
  have b := Nat.mod_lt (rankMod p x+k) (by omega : 0<p)
  obtain ⟨⟨w,s,r⟩,t⟩ := toResidue h c b a
  have m : rankMod p (jump p n k x)=(rankMod p x+k)%p := by
    change rank (jump p n k x)%p=(((rankMod p x+k)%p:Nat):Int)%p at r
    unfold rankMod at *
    rcases h with rfl|rfl <;> omega
  exact ⟨⟨w,s⟩,m,by rw [m];exact t⟩

theorem additive (h : p=5 ∨ p=7) (c : EqualTotals p n) (v : part n x) (k m : Nat) :
    jump p n m (jump p n k x)=jump p n (k+m) x := by
  obtain ⟨_,f,z⟩ := effect h c v k
  conv => lhs; rw [jump];dsimp only;rw [z,f,Nat.mod_add_mod,Nat.add_assoc]
  rfl

theorem period (h : p=5 ∨ p=7) (c : EqualTotals p n) (v : part n x) {k : Nat}
    (a : k%p=0) : jump p n k x=x := by
  obtain ⟨l,u⟩ := residue h v
  unfold jump;dsimp only;rw [← Nat.add_mod_mod,a,Nat.add_zero,Nat.mod_eq_of_lt l]
  exact (toZero h c l u).2

def iterate (f : Shape → Shape) (x : Shape) : Nat → Shape
| 0 => x
| k+1 => f (iterate f x k)

theorem iterateEq (h : p=5 ∨ p=7) (c : EqualTotals p n) (v : part n x) (k : Nat) :
    iterate (forward p n) x k=jump p n k x := by
  induction k with
  | zero => exact (period h c v (Nat.zero_mod p)).symm
  | succ k ih => rw [iterate,ih,forward,additive h c v]

theorem reversal (h : p=5 ∨ p=7) (c : EqualTotals p n) (v : part n x) :
    forward p n (conjugate (forward p n x))=conjugate x := by
  obtain ⟨l,u⟩ := residue h v
  let d:=DP.table p n
  let i:=rankMod p x
  let j:=(i+1)%p
  let z:=pull p n d i x
  obtain ⟨q,r⟩ := toZero h c l u
  change validInput p n 0 z at q
  have t : validInput p n 0 (conjugate z) := neg h q (by simp)
  have b : j<p := Nat.mod_lt _ (by omega)
  have M : conjugate (forward p n x)=push p n d ((p-j)%p) (conjugate z) :=
    mirror h c b q
  have L : (p-j)%p<p := Nat.mod_lt _ (by omega)
  obtain ⟨⟨_,_,R⟩,T⟩ := toResidue h c L t
  have E : rankMod p (push p n d ((p-j)%p) (conjugate z))=(p-j)%p := by
    unfold d rankMod;rcases h with rfl|rfl <;> omega
  have N : ((p-j)%p+1)%p=(p-i)%p := by
    change i<p at l;unfold j;rcases h with rfl|rfl <;> omega
  rw [M,forward,jump]
  dsimp only
  change push p n d _ (pull p n d _ (push p n d _ (conjugate z)))=_
  rw [E,T,N,← mirror h c l q,r]

def Laws (p n : Nat) :=
  ∀ x : Shape, IsPart x → x.sum=n →
    let f:=forward p n
    let b:=backward p n
    IsPart (f x) ∧ (f x).sum=n ∧ IsPart (b x) ∧ (b x).sum=n ∧
    rank (f x)%p=(rank x+1)%p ∧ b (f x)=x ∧ f (b x)=x ∧
    (∀ k, rankMod p (iterate f x k)=(rankMod p x+k)%p) ∧
    iterate f x p=x ∧ (∀ k, 0<k → k<p → iterate f x k≠x) ∧
    f (conjugate (f x))=conjugate x

theorem fromTotals (h : p=5 ∨ p=7) (c : EqualTotals p n) : Laws p n := by
  intro x v s
  have a : part n x := ⟨v,s⟩
  obtain ⟨⟨y,z⟩,r,_⟩ := effect h c a 1
  obtain ⟨w,t⟩ := (effect h c a (p-1)).1
  refine ⟨y,z,w,t,?_,?_,?_,?_,?_,?_,reversal h c a⟩
  · change rankMod p (forward p n x)=_ at r
    unfold rankMod at r
    rcases h with rfl|rfl <;> omega
  · rw [forward,backward,additive h c a];exact period h c a (by rcases h with rfl|rfl <;> decide)
  · rw [forward,backward,additive h c a];exact period h c a (by rcases h with rfl|rfl <;> decide)
  · intro k;rw [iterateEq h c a];exact (effect h c a _).2.1
  · rw [iterateEq h c a];exact period h c a (by simp)
  · intro k r s e
    rw [iterateEq h c a] at e
    have T := (effect h c a k).2.1
    rw [e] at T
    rcases h with rfl|rfl <;> omega
#print axioms fromTotals
end OPAC.Grid
