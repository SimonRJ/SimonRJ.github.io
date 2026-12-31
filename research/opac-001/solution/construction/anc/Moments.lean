import Balance
namespace Strip
open OPAC OPAC.Port Classical
noncomputable section
variable {s : Bool} {n : Nat}
def failSum (ok : good s n) (f : Nat → Nat) :=
  total (pop n) fun d => if bad (Hybrid.T.half s) d then f (dist ok d) else 0
def moment (ok : good s n) (f : Nat → Nat) := total (pop n) (fun d => f (dist ok d))
theorem separate (ok : good s n) (f : Nat → Nat) :
    moment ok f=total (mainBlock (Hybrid.T.half s) n) (fun d => f (dist ok d))+failSum ok f := by
  unfold moment mainBlock failSum total;generalize pop n=l
  induction l with
  | nil => rfl
  | cons d t ih =>
    by_cases a : bad (Hybrid.T.half s) d <;> simp [a,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
theorem splitSize (h : Int) (n : Nat) :
    (parts n).length=(mainBlock h n).length+freq n (bad h) := by
  have e : (parts n).length=(pop n).length := by simp [pop]
  rw [e];unfold mainBlock freq;generalize pop n=l
  induction l with
  | nil => rfl
  | cons d t ih => by_cases a : bad h d <;> simp [a,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
theorem failBound (ok : good s n) (f : Nat → Nat) (k r S : Nat)
    (growth : ∀ i, f i≤S*i^r) :
    failSum ok f ≤ (S*(4*k)^r)*freq n (bad (Hybrid.T.half s))+
      (S*n^r)*freq n (narrow 14 k) := by
  rw [←countT,←countT,←mulT,←mulT,←addT]
  apply monoT;intro d a
  obtain ⟨v,c⟩ := (popSpec _ _).mp a
  by_cases b : bad (Hybrid.T.half s) d
  · by_cases u : narrow 14 k d
    · have e := Nat.le_trans (growth _) (Nat.mul_le_mul_left S (Nat.pow_le_pow_left (capDist ok v c) r))
      simp only [yes,ite_eq_left u,ite_eq_left b,Nat.mul_one];omega
    · have e := Nat.le_trans (growth _) (Nat.mul_le_mul_left S (Nat.pow_le_pow_left (earlyDist ok v k u) r))
      simp only [yes,ite_eq_right u,ite_eq_left b,Nat.mul_one];omega
  · simp [b]
def pN (s : Bool) := 2*halfN s+1
theorem tBound (s : Bool) (f : Nat → Nat) (r S : Nat) (growth : ∀ i, f i≤S*i^r) :
    target (halfN s) f≤7*(S*4^r) := by
  have h := twoSizes s
  have e (i : Nat) (hi : i≤4) := Nat.le_trans (growth i) (Nat.mul_le_mul_left S (Nat.pow_le_pow_left hi r))
  have a := e (halfN s) (by omega);have b := e (halfN s+1) (by omega)
  unfold target;rcases h with h|h <;> rw [h] at a b ⊢ <;> omega
theorem firstSmall (C : Nat) : ∃ N, ∀ n≥N, ∀ s, freq n (bad (Hybrid.T.half s))*C≤(parts n).length := by
  refine ⟨threshold (2*C+1),?_⟩
  intro n b s
  have j := firstRare (Hybrid.T.hp s) n (2*C+1) (by omega) b
  rw [Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm _ 2,Nat.mul_assoc] at j
  omega
theorem momentControl (r M : Nat) : ∃ N : Nat, ∀ n≥N, ∀ (s : Bool) (ok : good s n) (f : Nat → Nat) (S : Nat),
    (∀ i, f i≤S*i^r) →
    M*(pN s*moment ok f) ≤ M*(target (halfN s) f*(parts n).length)+S*(parts n).length ∧
    M*(target (halfN s) f*(parts n).length) ≤ M*(pN s*moment ok f)+S*(parts n).length := by
  let k := 4*cutAt r
  obtain ⟨N,a⟩ := firstSmall ((4*k)^r*(14*M))
  obtain ⟨L,b⟩ := rareTail r (14*M)
  obtain ⟨H,c⟩ := firstSmall (4^r*(7*M))
  refine ⟨N+L+H,?_⟩
  intro n hn s ok f S g
  let P := (parts n).length
  let A := freq n (bad (Hybrid.T.half s))
  let B := freq n (narrow 14 k)
  have aa : A*((4*k)^r*(14*M))≤P := a n (by omega) s
  have bb : B*n^r*(14*M)≤P := b n (by omega)
  have cc : A*(4^r*(7*M))≤P := c n (by omega) s
  have z : pN s ≤ 7 := by have := twoSizes s;unfold pN;omega
  have f1 : M*(pN s*failSum ok f) ≤ S*P := by
    have l := Nat.mul_le_mul_left M (Nat.mul_le_mul z (failBound ok f k r S g))
    have d := Nat.mul_le_mul_left S aa
    have e := Nat.mul_le_mul_left S bb
    change M*(pN s*failSum ok f) ≤ M*(7*(S*(4*k)^r*A+S*n^r*B)) at l
    have q : 2*(M*(7*(S*(4*k)^r*A+S*n^r*B))) =
        S*(A*((4*k)^r*(14*M))) + S*(B*n^r*(14*M)) := by grind
    omega
  have f2 : M*(target (halfN s) f*A) ≤ S*P := by
    have d := Nat.mul_le_mul_left M (Nat.mul_le_mul_right A (tBound s f r S g))
    rw [show M*(7*(S*4^r)*A)=S*(A*(4^r*(7*M))) by grind] at d
    exact Nat.le_trans d (Nat.mul_le_mul_left S cc)
  have e : pN s*total (mainBlock (Hybrid.T.half s) n) (fun d => f (dist ok d)) =
     target (halfN s) f*(mainBlock (Hybrid.T.half s) n).length := balance ok f
  rw [separate,Nat.mul_add (pN s),e,Nat.mul_add M]
  have q : M*(target (halfN s) f*(parts n).length)=
      M*(target (halfN s) f*(mainBlock (Hybrid.T.half s) n).length)+M*(target (halfN s) f*A) := by
    rw [splitSize (Hybrid.T.half s),Nat.mul_add,Nat.mul_add]
  rw [q];unfold P at *;omega
#print axioms momentControl
