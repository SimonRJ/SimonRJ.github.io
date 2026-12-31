import Corollary
namespace Strip.Analysis
open OPAC OPAC.Port
noncomputable section
-- The represented value is sup { A(t)/t | t positive }.
structure Name where
  val : Nat → Nat
  refineAt : ∀ t u, val t*u ≤ val (t*u)
  bound : ∃ c, ∀ t, val t ≤ t*c

def Cut := Nat → Nat → Prop
def value (a : Name) (x y : Nat) : Prop :=
  ∃ t, 0<t ∧ x*t < a.val t*y

def plus (A B : Cut) (x y : Nat) : Prop :=
  ∃ t u v, 0<t ∧ (u=0 ∨ A u t) ∧ (v=0 ∨ B v t) ∧ x*t < (u+v)*y
def divided (A : Cut) (n x y : Nat) := A (x*n) y
def root (d a b x y : Nat) :=
  ∃ j t : Nat, 0<t ∧ j^b ≤ t^b*d^a ∧ x*t<j*y
def power (r : Exponent) (d x y : Nat) :=
  ∃ a b, 0<a ∧ 0<b ∧ r.below a b ∧ root d a b x y

theorem maximum {r : Exponent} {t d j : Nat} (v : lower r d t j) :
    j ≤ approx r t d := by
  unfold approx
  exact (largest (lower r d t) (leastLower r d t) _ (above r d t)).choose_spec.2 j v

def powName (r : Exponent) (d : Nat) : Name where
  val t := approx r t d
  bound := ⟨d^r.bounded.choose,fun t => above r d t _ (brackets r t d).1⟩
  refineAt t u := by
    obtain ⟨a,b,h,k,v,e⟩ := (brackets r t d).1
    apply maximum
    refine ⟨a,b,h,k,v,?_⟩
    rw [Nat.mul_pow,Nat.mul_pow]
    exact Nat.le_trans (Nat.mul_le_mul_right _ e) (by rw [Nat.mul_right_comm];exact Nat.le_refl _)

theorem represents (r : Exponent) (d : Nat) : value (powName r d) = power r d := by
  funext x y;apply propext
  constructor
  · rintro ⟨t,h,e⟩
    obtain ⟨a,b,u,v,g,z⟩ := (brackets r t d).1
    exact ⟨a,b,u,v,g,_,t,h,z,e⟩
  · rintro ⟨a,b,u,v,g,j,t,h,z,e⟩
    exact ⟨t,h,Nat.lt_of_lt_of_le e (Nat.mul_le_mul_right y (maximum (r:=r) ⟨a,b,u,v,g,z⟩))⟩

def add (a b : Name) : Name where
  val t := a.val t+b.val t
  refineAt t u := by
    rw [Nat.add_mul];exact Nat.add_le_add (a.refineAt t u) (b.refineAt t u)
  bound := by
    obtain ⟨i,h⟩ := a.bound;obtain ⟨j,k⟩ := b.bound
    exact ⟨i+j,fun t => by rw [Nat.mul_add];exact Nat.add_le_add (h t) (k t)⟩

theorem raiseAt {a : Name} {x y : Nat} (v : value a x y) :
    ∃ t, 0<t ∧ ∀ u, 0<u → x*(t*u)<a.val (t*u)*y := by
  obtain ⟨t,h,e⟩ := v
  refine ⟨t,h,fun u hu => ?_⟩
  have s := Nat.mul_lt_mul_of_pos_right e hu
  rw [Nat.mul_assoc, Nat.mul_right_comm (a.val t)] at s
  exact Nat.lt_of_lt_of_le s (Nat.mul_le_mul_right y (a.refineAt t u))

theorem weak {a : Name} {x y : Nat} (v : x=0 ∨ value a x y) :
    ∃ t, 0<t ∧ ∀ u, 0<u → x*(t*u)≤a.val (t*u)*y := by
  rcases v with rfl|h
  · exact ⟨1,by decide,by simp⟩
  obtain ⟨t,h,e⟩ := raiseAt h
  exact ⟨t,h,fun u hu => Nat.le_of_lt (e u hu)⟩

theorem lowerUnit (a : Name) (t k : Nat) (ht : 0<t) :
    a.val t*k-1=0 ∨ value a (a.val t*k-1) (t*k) := by
  by_cases h : a.val t*k=0
  · exact Or.inl (by omega)
  right;refine ⟨t,ht,?_⟩
  rw [Nat.mul_comm t k,←Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (by omega) ht

theorem sumCut (a b : Name) : value (add a b) = plus (value a) (value b) := by
  funext x y;apply propext;constructor
  · rintro ⟨t,h,e⟩
    change x*t < (a.val t+b.val t)*y at e
    let k := 2*y+1
    refine ⟨t*k,_,_,Nat.mul_pos h (by unfold k;omega),lowerUnit a t k h,lowerUnit b t k h,?_⟩
    have v := Nat.mul_le_mul_right k e
    have w := Nat.mul_le_mul_right y (show (a.val t+b.val t)*k ≤
      (a.val t*k-1+(b.val t*k-1))+2 by rw [Nat.add_mul];omega)
    rw [Nat.succ_mul,Nat.mul_right_comm (a.val t+b.val t),Nat.mul_assoc x] at v
    rw [Nat.add_mul _ 2 y] at w
    unfold k at *
    omega
  · rintro ⟨t,u,v,ht,h,k,e⟩
    obtain ⟨i,hi,c⟩ := weak h
    obtain ⟨j,hj,d⟩ := weak k
    have s := d i hi
    rw [Nat.mul_comm j i] at s
    have w := Nat.add_le_add (c j hj) s
    rw [←Nat.add_mul,←Nat.add_mul] at w
    have z := Nat.mul_lt_mul_of_pos_right e (Nat.mul_pos hi hj)
    rw [Nat.mul_right_comm x,Nat.mul_right_comm (u+v)] at z
    have f := Nat.lt_of_lt_of_le z (Nat.mul_le_mul_right y w)
    rw [Nat.mul_right_comm (a.val (i*j)+b.val (i*j))] at f
    exact ⟨i*j,Nat.mul_pos hi hj,Nat.lt_of_mul_lt_mul_right f⟩
def zero : Name := ⟨fun _ => 0,by simp,⟨0,by simp⟩⟩
def sumNames {α : Type} (f : α → Name) : List α → Name
| [] => zero
| x::xs => add (f x) (sumNames f xs)
def sumReal {α : Type} (f : α → Cut) : List α → Cut
| [] => fun _ _ => False
| x::xs => plus (f x) (sumReal f xs)
theorem evalSum {α : Type} (f : α → Name) (xs : List α) :
    value (sumNames f xs) = sumReal (fun x => value (f x)) xs := by
  induction xs with
  | nil => funext x y;simp [value,sumNames,sumReal,zero]
  | cons x xs ih => rw [sumNames,sumCut,ih];rfl
theorem atSum {α : Type} (f : α → Name) (xs : List α) (t : Nat) :
    (sumNames f xs).val t = (xs.map fun x => (f x).val t).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumNames,add,ih]

-- Integer multiples via repeated real addition.
def times (n : Nat) (x : Cut) := sumReal (fun _ : Unit => x) (List.replicate n ())
def mulName (n : Nat) (a : Name) := sumNames (fun _ : Unit => a) (List.replicate n ())
theorem timesVal (n : Nat) (a : Name) (t : Nat) :
    (mulName n a).val t = n*a.val t := by
  induction n with
  | zero => rw [Nat.zero_mul];rfl
  | succ n ih =>
    unfold mulName at *
    rw [List.replicate_succ,sumNames,Nat.succ_mul,Nat.add_comm]
    change a.val t + _ = _
    rw [ih]

-- For every nonnegative rational x/y strictly below A, x/y - 1/M
-- is negative or strictly below B.
def within (M : Nat) (A B : Cut) :=
  ∀ x y, A x y → x*M<y ∨ B (x*M-y) (M*y)

theorem transfer (a b : Name) (p q M : Nat) (_hp : 0<p) (hq : 0<q) (hm : 0<M)
    (h : ∀ t, 2*M≤t → M*(q*a.val t) ≤ M*(p*b.val t)+t*(q*p)) :
    within M (divided (value a) p) (divided (value b) q) := by
  intro x y e
  obtain ⟨i,hi,c⟩ := raiseAt (a:=a) (x:=x*p) e
  let t := i*(2*M)
  have big : 2*M≤t := Nat.le_mul_of_pos_left _ hi
  have u : x*p*t<a.val t*y := c _ (by omega)
  by_cases s : x*M<y
  · exact Or.inl s
  right
  refine ⟨t,by omega,?_⟩
  have z := Nat.mul_lt_mul_of_pos_left u (Nat.mul_pos hm hq)
  have w := Nat.mul_le_mul_right y (h t big)
  have f : (x*M)*(q*t*p) < b.val t*(M*y)*p + y*(q*t*p) := by
    calc
      _ = M*q*(x*p*t) := by ac_rfl
      _ < M*q*(a.val t*y) := z
      _ = M*(q*a.val t)*y := by ac_rfl
      _ ≤ (M*(p*b.val t)+t*(q*p))*y := w
      _ = _ := by rw [Nat.add_mul];ac_rfl
  have j := Nat.sub_add_cancel (Nat.le_of_not_gt s)
  have g : (x*M-y)*(q*t*p) < b.val t*(M*y)*p := by
    have z : (x*M-y)*(q*t*p)+y*(q*t*p) = x*M*(q*t*p) := by rw [←Nat.add_mul,j]
    omega
  rw [show (x*M-y)*(q*t*p)=(x*M-y)*q*t*p by ac_rfl] at g
  exact Nat.lt_of_mul_lt_mul_right g

def average {n : Nat} {s : Bool} (ok : good s n) (r : Exponent) : Cut :=
  divided (sumReal (fun d => power r (dist ok d)) (pop n)) (parts n).length
def limit (s : Bool) (r : Exponent) : Cut :=
  let h := halfN s
  divided (plus (times h (power r (h+1))) (times (h+1) (power r h))) (pN s)

theorem positive (n : Nat) : 0<(parts n).length := by
  cases n with
  | zero =>
    have e : [] ∈ parts 0 := (Direct.partsEq _ _).mpr ⟨trivial,rfl⟩
    exact List.length_pos_of_mem e
  | succ n =>
    have e : [n+1] ∈ parts (n+1) := (Direct.partsEq _ _).mpr
      ⟨⟨by omega,Nat.le_refl _,trivial⟩,by simp⟩
    exact List.length_pos_of_mem e

theorem realMoments (r : Exponent) (M : Nat) (hm : 0<M) :
    ∃ N : Nat, ∀ n≥N, ∀ (s : Bool) (ok : good s n),
      within M (average ok r) (limit s r) ∧ within M (limit s r) (average ok r) := by
  obtain ⟨N,u⟩ := endpoint r M
  refine ⟨N,?_⟩
  intro n hn s ok
  let h := halfN s
  let a := sumNames (fun d => powName r (dist ok d)) (pop n)
  let b := add (mulName h (powName r (h+1))) (mulName (h+1) (powName r h))
  have a1 : average ok r = divided (value a) (parts n).length := by
    unfold a average;rw [evalSum];simp only [represents];rfl
  have b1 : limit s r = divided (value b) (pN s) := by
    unfold b limit;rw [sumCut];simp only [mulName,evalSum,represents,times];rfl
  have a2 (t : Nat) : a.val t = moment ok (approx r t) := by
    unfold a;rw [atSum];rfl
  have b2 (t : Nat) : b.val t = target (halfN s) (approx r t) := by
    unfold b;dsimp only [add];rw [timesVal,timesVal];rfl
  rw [a1,b1]
  have hp : 0<pN s := by unfold pN;omega
  constructor
  · apply transfer _ _ _ _ _ (positive n) hp hm
    intro t ht
    rw [a2,b2,Nat.mul_comm (parts n).length]
    have e := (u n hn s ok t ht).1
    rw [Nat.mul_add] at e
    omega
  · apply transfer _ _ _ _ _ hp (positive n) hm
    intro t ht
    rw [a2,b2,Nat.mul_comm (parts n).length,Nat.mul_comm (parts n).length]
    have e := (u n hn s ok t ht).2
    rw [Nat.mul_add] at e
    omega
#print axioms realMoments

-- A bounded rounded lower set of nonnegative rationals. Empty denotes zero.
structure IsReal (A : Cut) : Prop where
  proper : ∀ x, ¬ A x 0
  bound : ∃ c, ∀ x y, A x y → x < c*y
  down : ∀ x y u v, 0<y → x*v ≤ u*y → A u v → A x y
  rounded : ∀ x y, A x y → ∃ u v, 0<v ∧ x*v<u*y ∧ A u v

theorem isReal (a : Name) (p : Nat) (hp : 0<p) : IsReal (divided (value a) p) := by
  constructor
  · rintro x ⟨t,h,v⟩;simp at v
  · obtain ⟨c,e⟩ := a.bound
    refine ⟨c,?_⟩
    rintro x y ⟨t,h,v⟩
    have l := Nat.mul_le_mul_right t (Nat.le_mul_of_pos_right x hp)
    have j := Nat.mul_le_mul_right y (e t)
    rw [Nat.mul_comm t c,Nat.mul_right_comm c] at j
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt l (Nat.lt_of_lt_of_le v j))
  · rintro x y u v hy z ⟨t,h,e⟩
    refine ⟨t,h,?_⟩
    have l := Nat.mul_le_mul_right (p*t) z
    rw [show x*v*(p*t)=x*p*t*v by ac_rfl,show u*y*(p*t)=u*p*t*y by ac_rfl] at l
    have k := Nat.mul_lt_mul_of_pos_right e hy
    rw [Nat.mul_right_comm (a.val t)] at k
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt l k)
  · rintro x y ⟨t,h,e⟩
    let u := x*(p*t)+a.val t*y
    let v := 2*y*(p*t)
    have hy : 0<y := by
      apply Classical.byContradiction;intro z
      have : y=0 := by omega
      simp [this] at e
    refine ⟨u,v,Nat.mul_pos (Nat.mul_pos (by decide) hy) (Nat.mul_pos hp h),?_,t,h,?_⟩
    · rw [Nat.mul_assoc x] at e
      have g : x*(p*t)+x*(p*t) < u := by unfold u;omega
      rw [show x*v=(x*(p*t)+x*(p*t))*y by unfold v;rw [←Nat.two_mul];ac_rfl]
      exact Nat.mul_lt_mul_of_pos_right g hy
    · rw [Nat.mul_assoc x] at e
      have g : u < a.val t*y+a.val t*y := by unfold u;omega
      rw [Nat.mul_assoc u,show a.val t*v=(a.val t*y+a.val t*y)*(p*t) by unfold v;rw [←Nat.two_mul];ac_rfl]
      exact Nat.mul_lt_mul_of_pos_right g (Nat.mul_pos hp h)

theorem powerSup (r : Exponent) (d : Nat) (U : Cut) :
    (∀ x y, power r d x y → U x y) ↔
    ∀ a b, 0<a → 0<b → r.below a b → ∀ x y, root d a b x y → U x y := by
  constructor
  · exact fun h a b u v g x y e => h x y ⟨a,b,u,v,g,e⟩
  · rintro h x y ⟨a,b,u,v,g,e⟩;exact h a b u v g x y e

theorem powerReal (r : Exponent) (d : Nat) : IsReal (power r d) := by
  rw [←represents]
  have eq : divided (value (powName r d)) 1 = value (powName r d) := by funext x y;simp [divided]
  rw [←eq];exact isReal _ _ (by decide)
#print axioms isReal
#print axioms powerReal
#print axioms powerSup

def fromCut (A : Cut) (h : IsReal A) (pos : A 0 1) : Exponent where
  below := A
  some := by
    obtain ⟨a,b,k,e,u⟩ := h.rounded 0 1 pos
    exact ⟨a,b,by simpa using e,k,u⟩
  bounded := by
    obtain ⟨c,e⟩ := h.bound
    exact ⟨c,fun a b _ _ g => Nat.le_of_lt (e a b g)⟩

theorem positiveRealLimit (A : Cut) (h : IsReal A) (pos : A 0 1) :
    let r := fromCut A h pos
    (∀ n : Nat, ∀ (s : Bool) (ok : good s n), IsReal (average ok r) ∧ IsReal (limit s r)) ∧
    ∀ M : Nat, 0<M → ∃ N : Nat, ∀ n≥N, ∀ (s : Bool) (ok : good s n),
      within M (average ok r) (limit s r) ∧ within M (limit s r) (average ok r) := by
  intro r
  refine ⟨?_,realMoments r⟩
  intro n s ok
  constructor
  · have z := isReal (sumNames (fun d => powName r (dist ok d)) (pop n)) _ (positive n)
    rw [evalSum] at z
    simp only [represents] at z
    exact z
  · let k := halfN s
    have z := isReal (add (mulName k (powName r (k+1))) (mulName (k+1) (powName r k)))
      (pN s) (by unfold pN;omega)
    rw [sumCut] at z
    simp only [mulName,evalSum,represents] at z
    exact z
#print axioms positiveRealLimit
end
end Strip.Analysis
