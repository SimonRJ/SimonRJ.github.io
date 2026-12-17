import OPAC016

/-!
The signed-shift rule for cyclic itineraries. The number of selected bits in a
primitive period determines whether the return on equal itineraries preserves
or reverses order. The latter case allows a doubled period.
-/
namespace Valley
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {n : ℕ} {S : Finset (Fin (n+1))} {x y : Fin (n+1)} {q : ℕ}

abbrev Stream := ℕ → Prop

def tape (S : Finset (Fin (n+1))) (x : Fin (n+1)) : Stream :=
  fun i => (encode S)^[i+1] x ∈ S

def weight (w : Stream) (t : ℕ) := ∑ i ∈ range t, if w i then 1 else 0

def Shift (a : ℕ) (w : Stream) : Stream := fun i => w (a+i)

theorem tape_shift (S : Finset (Fin (n+1))) (x : Fin (n+1)) (a : ℕ) :
    tape S ((encode S)^[a] x) = Shift a (tape S x) := by
  funext i
  simp only [tape,Shift,←Function.iterate_add_apply,show i+1+a=a+i+1 by omega]

theorem tape_periodic (S : Finset (Fin (n+1))) (x : Fin (n+1)) :
    ∃ q, 0<q ∧ Shift q (tape S x) = tape S x := by
  refine ⟨period (encode S) x,(period_spec _ _).1,?_⟩
  rw [←tape_shift,(period_spec _ _).2.2]

def primitive (S : Finset (Fin (n+1))) (x : Fin (n+1)) :=
  Nat.find (tape_periodic S x)

theorem primitive_spec (S : Finset (Fin (n+1))) (x : Fin (n+1)) :
    0<primitive S x ∧ Shift (primitive S x) (tape S x) = tape S x :=
  Nat.find_spec (tape_periodic S x)

theorem primitive_le (S : Finset (Fin (n+1))) (x : Fin (n+1)) :
    primitive S x ≤ period (encode S) x := by
  apply Nat.find_min' (tape_periodic S x)
  exact ⟨(period_spec _ _).1,by rw [←tape_shift,(period_spec _ _).2.2]⟩

theorem weight_add (w : Stream) (a b : ℕ) :
    weight w (a+b) = weight w a + weight (Shift a w) b := by
  unfold weight Shift
  rw [sum_range_add]

theorem weight_mul (w : Stream) (p : Shift q w = w) (a : ℕ) :
    weight w (q*a) = weight w q * a := by
  induction a with
  | zero => simp [weight]
  | succ a ih =>
    rw [Nat.mul_succ,add_comm (q*a),weight_add,p,ih,Nat.mul_succ,add_comm]

theorem step_order (S : Finset (Fin (n+1))) (i j : Fin (n+1))
    (equal : encode S i ∈ S ↔ encode S j ∈ S) :
    encode S i < encode S j ↔
      (if encode S i ∈ S then j<i else i<j) := by
  have b : ∀ u v : Fin (n+1), Before S (encode S u) (encode S v) ↔ u<v := by
    intro u v
    rw [←rank_iff,rank_encode,rank_encode]
  split
  · rename_i h
    rw [←b j i]
    simp [Before,h,equal.mp h]
  · rename_i h
    rw [←b i j]
    simp [Before,h,mt equal.mpr h]

theorem transport (S : Finset (Fin (n+1))) (x y : Fin (n+1)) (t : ℕ)
    (same : ∀ j<t, tape S x j ↔ tape S y j) :
    ((encode S)^[t] x < (encode S)^[t] y ↔
      (if weight (tape S x) t % 2 = 0 then x<y else y<x)) := by
  induction t with
  | zero => simp [weight]
  | succ t ih =>
    have eq := same t (by omega)
    unfold tape at eq
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at eq
    have h := ih (fun j hj => same j (by omega))
    have inj : (encode S)^[t] x = (encode S)^[t] y ↔ x=y :=
      ((encode S).injective.iterate t).eq_iff
    have add : weight (tape S x) (t+1) =
        weight (tape S x) t + if encode S ((encode S)^[t] x) ∈ S then 1 else 0 := by
      rw [weight,sum_range_succ]
      simp only [tape,Function.iterate_succ_apply',weight]
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',step_order _ _ _ eq,add]
    split_ifs at h ⊢ <;> omega

theorem repeats_even_fixed (p : Shift q (tape S x)=tape S x)
    (even : weight (tape S x) q % 2=0) : (encode S)^[q] x = x := by
  let a (j : ℕ) := (encode S)^[q*j] x
  have end_eq : a (period (encode S) x) = x := by
    unfold a
    rw [Nat.mul_comm q,Function.iterate_mul]
    exact Function.iterate_fixed (period_spec _ _).2.2 q
  have same : tape S ((encode S)^[q] x)=tape S x := by rw [tape_shift,p]
  have ord (j : ℕ) : (a j < a (j+1) ↔ x < (encode S)^[q] x) ∧
      (a (j+1) < a j ↔ (encode S)^[q] x < x) := by
    have ev : weight (tape S x) (q*j) % 2=0 := by rw [weight_mul _ p,Nat.mul_mod,even];simp
    have h := transport S x ((encode S)^[q] x) (q*j) (by rw [same];simp)
    have g := transport S ((encode S)^[q] x) x (q*j) (by rw [same];simp)
    rw [if_pos ev,←Function.iterate_add_apply] at h
    rw [same,if_pos ev,←Function.iterate_add_apply] at g
    unfold a
    rw [Nat.mul_succ]
    exact ⟨h,g⟩
  have bound (j : ℕ) : (x < (encode S)^[q] x → x ≤ a j) ∧
      ((encode S)^[q] x < x → a j ≤ x) := by
    induction j with
    | zero => simp [a]
    | succ j ih =>
      exact ⟨fun t => (ih.1 t).trans ((ord j).1.mpr t).le,
        fun t => ((ord j).2.mpr t).le.trans (ih.2 t)⟩
  let j := period (encode S) x-1
  have z : a (j+1)=x := by
    rw [show j+1=period (encode S) x by unfold j;have := (period_spec (encode S) x).1;omega,end_eq]
  rcases lt_trichotomy ((encode S)^[q] x) x with h|h|h
  · have t := (ord j).2.mpr h
    rw [z] at t
    exact (not_lt_of_ge ((bound j).2 h) t).elim
  · exact h
  have t := (ord j).1.mpr h
  rw [z] at t
  exact (not_lt_of_ge ((bound j).1 h) t).elim

theorem double_fixed (p : Shift q (tape S x)=tape S x) :
    (encode S)^[2*q] x=x := by
  rw [two_mul]
  apply repeats_even_fixed
  · have e : Shift (q+q) (tape S x)=Shift q (Shift q (tape S x)) := by
      funext i
      simp [Shift,add_assoc]
    rw [e,p,p]
  rw [weight_add,p]
  omega

theorem cycle_rule (S : Finset (Fin (n+1))) (x : Fin (n+1)) :
    period (encode S) x = primitive S x ∨
    (period (encode S) x = 2*primitive S x ∧ weight (tape S x) (primitive S x) % 2 = 1) := by
  obtain ⟨pp,p⟩ := primitive_spec S x
  have t := primitive_le S x
  by_cases eq : period (encode S) x = primitive S x
  · exact Or.inl eq
  right
  have z := double_fixed p
  have h := period_min (encode S) x _ (by omega) z
  constructor
  · by_contra! b
    obtain ⟨e,u⟩ := equal_iterates (encode S) x (show period (encode S) x < 2*primitive S x by omega)
      ((period_spec (encode S) x).2.2.trans z.symm)
    have := period_min (encode S) x _ e u
    omega
  by_contra! b
  have z' := repeats_even_fixed p (by omega)
  have := period_min (encode S) x _ pp z'
  omega

theorem odd_fixed_unique (same : tape S x=tape S y)
    (odd : weight (tape S x) q % 2=1)
    (fx : (encode S)^[q] x=x) (fy : (encode S)^[q] y=y) : x=y := by
  have h := transport S x y q (by rw [same];simp)
  rw [fx,fy,if_neg (by omega)] at h
  omega

#print axioms primitive_le
#print axioms transport
#print axioms repeats_even_fixed
#print axioms cycle_rule
#print axioms odd_fixed_unique
end
end Valley
