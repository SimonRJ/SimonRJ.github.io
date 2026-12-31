import TailSmall

/-! Fast exact integer coefficient tables. The prefix of a series is
stored as a single natural number in base B. Equality modulo B^k is
sufficient for the first k coefficients. The digit extraction theorem
requires a proved strict coefficient bound, so no carry is ignored. -/
namespace OPAC.Tail.Packed

def series (B : Nat) (f : Digits) : Nat → Nat
| 0 => 0
| n+1 => series B f n + B^n * f n

theorem seriesBound {B k : Nat} {f : Digits} (_p : 0<B)
    (h : ∀ i, i<k → f i<B) : series B f k<B^k := by
  induction k with
  | zero => simp [series]
  | succ k ih =>
    have u := ih (fun i b => h i (by omega))
    have v := Nat.mul_le_mul_left (B^k) (show f k+1≤B from h k (by omega))
    rw [Nat.mul_add,Nat.mul_one] at v
    rw [series,Nat.pow_succ]
    omega

def digit (B w n : Nat) := w / B^n % B

theorem digitSpec {B k w : Nat} {f : Digits} (p : 0<B)
    (h : ∀ i, i<k → f i<B)
    (m : ∀ r, r≤k → w%B^r=series B f r%B^r) {n : Nat} (u : n<k) :
    digit B w n=f n := by
  have v := seriesBound p (k:=n) (f:=f) (fun i hi => h i (by omega))
  have z := seriesBound p (k:=n+1) (f:=f) (fun i hi => h i (by omega))
  rw [digit,←Nat.mod_mul_right_div_self,←Nat.pow_succ,m _ u,Nat.mod_eq_of_lt z,series,
    Nat.add_mul_div_left _ _ (Nat.pow_pos p),Nat.div_eq_of_lt v,Nat.zero_add]

theorem reduce {x y B k n : Nat} (e : x%B^k=y%B^k) (u : n≤k) : x%B^n=y%B^n := by
  rw [←Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow B u),e,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow B u)]

theorem addEq {x y a b r : Nat} (h : x%r=y%r) (g : a%r=b%r) :
    (x+a)%r=(y+b)%r := by rw [Nat.add_mod,h,g,←Nat.add_mod]

theorem shiftEq {B k n x y : Nat} (h : x%B^(n-k)=y%B^(n-k)) :
    B^k*x%B^n=B^k*y%B^n := by
  by_cases u : k≤n
  · have t : B^n=B^k*B^(n-k) := by rw [← Nat.pow_add, Nat.add_sub_of_le u]
    rw [t,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,h]
  · obtain ⟨a,e⟩ := Nat.pow_dvd_pow B (show n≤k by omega)
    rw [e,Nat.mul_assoc,Nat.mul_assoc (B^n) a y,Nat.mul_mod_right,Nat.mul_mod_right]

theorem stepSeries (B k n : Nat) (f g v : Digits)
    (h : ∀ i, g i=f i+(if k≤i then v (i-k) else 0)) :
    series B g n=series B f n+B^k*series B v (n-k) := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    rw [series,series,ih,h]
    by_cases s : k≤n
    · rw [ite_eq_left s,show n+1-k=n-k+1 by omega,series,Nat.mul_add,
        Nat.mul_add (B^k),←Nat.mul_assoc (B^k) (B^(n-k)),←Nat.pow_add,Nat.add_sub_of_le s]
      omega
    · rw [ite_eq_right s,show n+1-k=0 by omega,show n-k=0 by omega]
      simp [series]

def table (B K : Nat) (f : Digits) (w : Nat) :=
  ∀ r, r≤K → w%B^r=series B f r%B^r

theorem update {B K k w y z : Nat} {f g v : Digits}
    (h : ∀ i, g i=f i+(if k≤i then v (i-k) else 0))
    (a : table B K f w)
    (b : ∀ n, n≤K → y%B^(n-k)=series B v (n-k)%B^(n-k))
    (e : z%B^K=(w+B^k*y)%B^K) : table B K g z := by
  intro n l
  rw [reduce e l,stepSeries B k n f g v h]
  exact addEq (a n l) (shiftEq (b n l))

theorem repeatUpdate {B K k w z : Nat} {f g : Digits}
    (t : 0<k) (h : ∀ i, g i=f i+(if k≤i then g (i-k) else 0))
    (a : table B K f w) (e : z%B^K=(w+B^k*z)%B^K) : table B K g z := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro l
    by_cases u : n=0
    · subst n;simp [Nat.mod_one]
    rw [reduce e l,stepSeries B k n f g g h]
    exact addEq (a n l) (shiftEq (ih (n-k) (by omega) (by omega)))

def geom (a r : Nat) := (a^r-1)/(a-1)

theorem geomLaw {a : Nat} (p : 1<a) (r : Nat) :
    a^r+geom a r=1+a*geom a r := by
  have pos : 0<a-1 := by omega
  have z : a-1 ∣ a^r-1 := by
    induction r with
    | zero => simp
    | succ r ih =>
      have h := Nat.pow_pos (n:=r) (show 0<a by omega)
      have m := Nat.mul_le_mul_right a h
      rw [Nat.one_mul] at m
      rw [Nat.pow_succ,show a^r*a-1=(a^r-1)*a+(a-1) by rw [Nat.sub_mul,Nat.one_mul];omega]
      exact Nat.dvd_add (Nat.dvd_mul_right_of_dvd ih _) (Nat.dvd_refl _)
  have e : (a-1)*geom a r=a^r-1 := by
    rw [Nat.mul_comm,geom,Nat.div_mul_cancel z]
  rw [Nat.sub_mul,Nat.one_mul] at e
  have h := Nat.pow_pos (n:=r) (show 0<a by omega)
  have m := Nat.mul_le_mul_right (geom a r) (show 1≤a by omega)
  rw [Nat.one_mul] at m
  omega

def iterateFactor (B K k w : Nat) :=
  (w*geom (B^k) (K/k+1)) % B^K

theorem factorEq (B K k w : Nat) (p : 1<B) (t : 0<k) :
    iterateFactor B K k w%B^K=(w+B^k*iterateFactor B K k w)%B^K := by
  have r := Nat.pow_le_pow_right (show 0<B by omega) (show 1≤k by omega)
  rw [Nat.pow_one] at r
  have f := geomLaw (a:=B^k) (by omega) (K/k+1)
  let z := w*geom (B^k) (K/k+1)
  have e : w*(B^k)^(K/k+1)+z=w+B^k*z := by
    have g := congrArg (fun y => w*y) f
    rw [Nat.mul_add,Nat.mul_add w 1,Nat.mul_one,Nat.mul_left_comm w (B^k)] at g
    exact g
  have bound : K≤k*(K/k+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    have := Nat.div_add_mod K k
    have := Nat.mod_lt K t
    omega
  obtain ⟨u,g⟩ := Nat.pow_dvd_pow B bound
  rw [←Nat.pow_mul,g,Nat.mul_left_comm w (B^K)] at e
  have q := congrArg (fun y => y%B^K) e
  rw [Nat.mul_add_mod_self_left] at q
  change (z%B^K)%B^K=(w+B^k*(z%B^K))%B^K
  rw [Nat.mod_mod,←Nat.add_mod_mod,Nat.mul_mod (B^k) (z%B^K),Nat.mod_mod,
    ←Nat.mul_mod,Nat.add_mod_mod]
  exact q

#print axioms digitSpec
#print axioms repeatUpdate
#print axioms factorEq
end OPAC.Tail.Packed
