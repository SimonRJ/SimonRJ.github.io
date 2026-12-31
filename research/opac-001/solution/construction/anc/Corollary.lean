import Moments
namespace Strip
open Classical OPAC OPAC.Port
noncomputable section
-- Positive rational approximants a/b from below. No locatedness or
-- decidability assumption is needed. The results hold for all bounded
-- nonempty families, in particular the positive rational cut of a real.
structure Exponent where
  below : Nat → Nat → Prop
  some : ∃ a b, 0<a ∧ 0<b ∧ below a b
  bounded : ∃ R : Nat, ∀ a b, 0<a → 0<b → below a b → a≤R*b
def lower (r : Exponent) (d t j : Nat) : Prop :=
  ∃ a b, 0<a ∧ 0<b ∧ r.below a b ∧ j^b≤t^b*d^a
theorem leastLower (r : Exponent) (d t : Nat) : lower r d t 0 := by
  obtain ⟨a,b,u,v,h⟩ := r.some
  exact ⟨a,b,u,v,h,by rw [Nat.zero_pow (by omega)];omega⟩
theorem above (r : Exponent) (d t j : Nat) (e : lower r d t j) :
    j ≤ t*d^r.bounded.choose := by
  obtain ⟨a,b,u,v,h,w⟩ := e
  apply Classical.byContradiction;intro bad
  have l := Nat.pow_lt_pow_left (Nat.lt_of_not_ge bad) (Nat.ne_of_gt v)
  rw [Nat.mul_pow,←Nat.pow_mul] at l
  have step : d^a ≤ d^(r.bounded.choose*b) := by
    by_cases z : d=0
    · rw [z,Nat.zero_pow u];exact Nat.zero_le _
    · exact Nat.pow_le_pow_right (by omega) (r.bounded.choose_spec a b u v h)
  exact Nat.not_le_of_lt l (Nat.le_trans w (Nat.mul_le_mul_left _ step))
theorem largest (P : Nat → Prop) (zero : P 0) (n : Nat) (bound : ∀ j, P j → j≤n) :
    ∃ j, P j ∧ ∀ i, P i → i≤j := by
  induction n with
  | zero => exact ⟨0,zero,bound⟩
  | succ n ih =>
    by_cases h : P (n+1)
    · exact ⟨_,h,bound⟩
    · exact ih fun i e => by
        have := bound i e
        have : i≠n+1 := fun q => h (q ▸ e)
        omega
def approx (r : Exponent) (t d : Nat) :=
  (largest (lower r d t) (leastLower r d t) _ (above r d t)).choose
theorem brackets (r : Exponent) (t d : Nat) :
    lower r d t (approx r t d) ∧ ¬lower r d t (approx r t d+1) := by
  have a := (largest (lower r d t) (leastLower r d t) _ (above r d t)).choose_spec
  exact ⟨a.1,fun e => Nat.not_succ_le_self _ (a.2 _ e)⟩
def close (M U V tol : Nat) := M*U≤M*V+tol ∧ M*V≤M*U+tol
theorem moments (r : Exponent) (M : Nat) :
    ∃ N : Nat, ∀ n≥N, ∀ (s : Bool) (ok : good s n) (t : Nat),
      close M (pN s*moment ok (approx r t))
        (target (halfN s) (approx r t)*(parts n).length) (t*(parts n).length) := by
  obtain ⟨N,u⟩ := momentControl r.bounded.choose M
  exact ⟨N,fun n h s ok t => u n h s ok _ t (fun i => above r i t _ (brackets r t i).1)⟩
theorem means (M : Nat) :
    ∃ N : Nat, ∀ n≥N,
      (∀ ok : good false n, close M (5*moment (s:=false) (n:=n) ok id) (12*(parts n).length) (parts n).length) ∧
      (∀ ok : good true n, close M (7*moment (s:=true) (n:=n) ok id) (24*(parts n).length) (parts n).length) := by
  obtain ⟨N,u⟩ := momentControl 1 M
  refine ⟨N,?_⟩
  intro n h
  constructor <;> intro ok
  · have g := u n h false ok id 1 (by simp)
    rw [Nat.one_mul] at g;exact g
  · have g := u n h true ok id 1 (by simp)
    rw [Nat.one_mul] at g;exact g
theorem corollary (r : Exponent) (M : Nat) :
    ∃ N : Nat, ∀ n≥N, ∀ (s : Bool) (ok : good s n),
    freq n (fun d => ¬live (Hybrid.T.half s) d) * 2^(n.sqrt/(2*unitCost 1)) ≤ (parts n).length ∧
    ∀ t : Nat, close M (pN s*moment ok (approx r t))
       (target (halfN s) (approx r t)*(parts n).length) (t*(parts n).length) := by
  obtain ⟨N,h⟩ := moments r M
  exact ⟨N,fun n hn s ok => ⟨expBound (Hybrid.T.hp s) n,h n hn s ok⟩⟩
#print axioms corollary
#print axioms means
#print axioms brackets

-- The two endpoints of each rational cell may differ by one unit.
-- This compares the upper sum on each side to the lower sum on the other.
theorem endpoint (r : Exponent) (M : Nat) :
    ∃ N : Nat, ∀ n≥N, ∀ (s : Bool) (ok : good s n) (t : Nat), 2*M≤t →
      let P := (parts n).length
      let X := pN s*moment ok (approx r t)
      let Y := target (halfN s) (approx r t)*P
      M*(X+pN s*P)≤M*Y+t*(pN s*P) ∧ M*(Y+pN s*P)≤M*X+t*(pN s*P) := by
  obtain ⟨N,e⟩ := moments r (2*M)
  refine ⟨N,?_⟩
  intro n hn s ok t ht
  obtain ⟨a,b⟩ := e n hn s ok t
  let P := (parts n).length
  let X := pN s*moment ok (approx r t)
  let Y := target (halfN s) (approx r t)*P
  change 2*M*X≤2*M*Y+t*P at a
  change 2*M*Y≤2*M*X+t*P at b
  change M*(X+pN s*P)≤M*Y+t*(pN s*P) ∧ M*(Y+pN s*P)≤M*X+t*(pN s*P)
  have l := Nat.mul_le_mul_left t (Nat.le_mul_of_pos_left P (show 0<pN s by unfold pN;omega))
  have k := Nat.mul_le_mul_right (pN s*P) ht
  rw [Nat.mul_assoc] at k
  rw [Nat.mul_assoc,Nat.mul_assoc 2 M Y] at a
  rw [Nat.mul_assoc,Nat.mul_assoc 2 M X] at b
  rw [Nat.mul_add M X,Nat.mul_add M Y];omega
#print axioms endpoint
