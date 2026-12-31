import TailPacked

/-! A packed version of the exact Dyson recurrence.
The constant term is removed from the upper rank counts. -/
namespace OPAC.Tail.Packed

theorem addSeries (B k : Nat) (f g : Digits) :
    series B (fun n => f n+g n) k = series B f k + series B g k := by
  induction k with
  | zero => simp [series]
  | succ k ih =>
    rw [series,series,series,ih,Nat.mul_add];omega

theorem zeroSeries (B k : Nat) : series B (fun _ => 0) k=0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [series,ih,Nat.mul_zero,Nat.add_zero]

theorem scaleSeries (B k r : Nat) (f : Digits) :
    series B (fun n => r*f n) k = r*series B f k := by
  induction k with
  | zero => simp [series]
  | succ k ih =>
    rw [series,series,ih,Nat.mul_add r, Nat.mul_left_comm (B^k) r]

theorem seriesMod (B k i : Nat) (f : Digits) (h : i≤k) :
    series B f k%B^i=series B f i%B^i := by
  induction k with
  | zero => rw [show i=0 by omega]
  | succ k ih =>
    by_cases q : i=k+1
    · rw [q]
    have t : i≤k := by omega
    obtain ⟨r,u⟩ := Nat.pow_dvd_pow B t
    rw [series,u,Nat.mul_assoc,Nat.add_mul_mod_self_left,ih t]

theorem readSeries {B k i : Nat} {f : Digits} (p : 0<B)
    (h : ∀ n, n<k → f n<B) (b : i<k) :
    digit B (series B f k) i=f i :=
  digitSpec p h (fun _ t => seriesMod _ _ _ _ t) b

theorem shiftSeriesMod (B k j : Nat) (f : Digits) :
    B^j*series B f k%B^k=B^j*series B f (k-j)%B^k :=
  shiftEq (seriesMod _ _ _ _ (by omega))

theorem pSeries {B k : Nat} (pos : 0<k) (hb : 1<B) (bound : ∀ i, i<k → P i<B) :
    allP B k k=series B P k := by
  have u := allPSpec B k k hb k (Nat.le_refl _)
  have e : series B (restricted k) k=series B P k := by
    suffices ∀ r, r≤k → series B (restricted k) r=series B P r from this k (Nat.le_refl _)
    intro r
    induction r with
    | zero => intro; rfl
    | succ r ih =>
      intro t
      rw [series,series,restrictAll _ _ (by omega),ih (by omega)]
  rw [e,Nat.mod_eq_of_lt (seriesBound (by omega) bound)] at u
  cases k with
  | zero =>
    omega
  | succ k =>
    rw [allP,iterateFactor,Nat.mod_mod] at u
    exact u

def cumulative (m n : Nat) :=
  if n=0 then 0 else (above n m).length

theorem cumulativeBound (m n : Nat) : cumulative m n≤P n := by
  rw [cumulative]
  split
  · omega
  · exact List.length_filter_le _ _

def complement (m n : Nat) := P n-cumulative m n

theorem cumulativeStep (m n : Nat) : cumulative m n =
    (if m+1≤n then complement (m+3) (n-(m+1)) else 0) := by
  by_cases t : n=0
  · rw [cumulative,ite_eq_left t,ite_eq_right (by omega)]
  rw [cumulative,ite_eq_right t]
  split
  · have e := recAbove n m (by omega)
    rw [complement,cumulative,show n-(m+1)=n-1-m by omega]
    split
    · rename_i u
      rw [noAbove (n-1-m) (m+3) (by omega) (by omega),List.length_nil] at e
      omega
    · omega
  · rw [noAbove _ _ (by omega) (by omega)];rfl

theorem complementSeries (B k m : Nat) :
    series B P k - series B (cumulative m) k=series B (complement m) k := by
  have e : P=(fun i => complement m i+cumulative m i) := by
    funext n
    exact (Nat.sub_add_cancel (cumulativeBound m n)).symm
  rw [e,addSeries,Nat.add_sub_cancel]

def vec (B K V : Nat) : Nat → Nat → Nat
| 0,_ => 0
| f+1,m => if K≤m then 0 else (B^(m+1)*(V - vec B K V f (m+3)))%B^K

theorem vanishingSeries (B k m : Nat) (hi : k≤m) :
    series B (cumulative m) k=0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [series,ih (by omega),cumulativeStep,ite_eq_right (by omega)]
    omega

theorem vecSpec {B K : Nat} (p : 0<B) (bound : ∀ i, i<K → P i<B)
    (f m : Nat) (h : K≤m+f) :
    vec B K (series B P K) f m=series B (cumulative m) K := by
  induction f generalizing m with
  | zero => rw [vec,vanishingSeries _ _ _ (by omega)]
  | succ f ih =>
    rw [vec]
    split
    · rw [vanishingSeries _ _ _ (by omega)]
    · rw [ih _ (by omega),complementSeries,shiftSeriesMod]
      have e := stepSeries B (m+1) K (fun _ => 0) (cumulative m)
        (complement (m+3)) (by intro i; rw [Nat.zero_add,cumulativeStep])
      rw [zeroSeries,Nat.zero_add] at e
      rw [←e,Nat.mod_eq_of_lt (seriesBound p _)]
      exact fun i u => Nat.lt_of_le_of_lt (cumulativeBound m i) (bound _ u)

#print axioms vecSpec
end OPAC.Tail.Packed
