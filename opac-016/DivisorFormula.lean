import LabelAlgorithm

/-! From the combinatorial inventory to the signed divisor formula.
The symbol mu is defined by its integer divisor-sum characterization. -/
namespace Valley.Divisor
open Finset
set_option maxHeartbeats 2400000
noncomputable section

def muAux : ℕ → ℕ → ℤ
  | 0, _ => 0
  | t+1, n => (if n=1 then 1 else 0) - ∑ d ∈ (repeats n 0).erase n, muAux t d

def mu (n : ℕ) := muAux n n

theorem smaller (n d : ℕ) (h : 0<n) (hd : d ∈ (repeats n 0).erase n) : d<n := by
  obtain ⟨ne,w⟩ := mem_erase.mp hd
  exact lt_of_le_of_ne (Nat.le_of_dvd h ((mem_repeats h).mp w).2.1) ne

theorem stable (n : ℕ) (h : 0<n) (t : ℕ) (ht : n≤t) : muAux t n = mu n := by
  induction n using Nat.strong_induction_on generalizing t with
  | h n ih =>
    unfold mu
    cases t with
    | zero => omega
    | succ t =>
      cases n with
      | zero => omega
      | succ n =>
        rw [muAux,muAux]
        congr 1
        apply sum_congr rfl
        intro d hd
        have l := smaller (n+1) d h hd
        have pos := ((mem_repeats h).mp (mem_erase.mp hd).2).1
        exact (ih d l pos t (by omega)).trans (ih d l pos n (by omega)).symm

theorem divisor_sum (n : ℕ) (h : 0<n) :
    ∑ d ∈ repeats n 0, mu d = if n=1 then 1 else 0 := by
  have mem : n ∈ repeats n 0 := (mem_repeats h).mpr ⟨h,dvd_refl _,dvd_zero _⟩
  rw [←add_sum_erase _ _ mem,←stable n h (n+1) (by omega),muAux]
  have e : ∑ d ∈ (repeats n 0).erase n, muAux n d =
      ∑ d ∈ (repeats n 0).erase n, mu d := by
    apply sum_congr rfl
    intro d hd
    exact stable d ((mem_repeats h).mp (mem_erase.mp hd).2).1 n (smaller n d h hd).le
  rw [e,sub_add_cancel]

theorem inversion (F G : ℕ → ℕ → ℤ)
    (relation : ∀ r j, 0<r → G r j = ∑ d ∈ repeats r j, F (r/d) (j/d))
    (r j : ℕ) (hr : 0<r) :
    ∑ d ∈ repeats r j, mu d * G (r/d) (j/d) = F r j := by
  calc
    _ = ∑ d ∈ repeats r j, ∑ e ∈ repeats (r/d) (j/d),
          mu d * F (r/(d*e)) (j/(d*e)) := by
      apply sum_congr rfl
      intro d hd
      obtain ⟨p,t,_⟩ := (mem_repeats hr).mp hd
      have a : 0 < r/d := Nat.div_pos (Nat.le_of_dvd hr t) p
      rw [relation _ _ a, mul_sum]
      simp_rw [Nat.div_div_eq_div_mul]
    _ = ∑ k ∈ repeats r j, ∑ d ∈ repeats k 0, mu d * F (r/k) (j/k) := by
      rw [sum_sigma',sum_sigma']
      apply sum_bij (fun z _ => ⟨z.1*z.2,z.1⟩)
      · rintro ⟨d,e⟩ hz
        obtain ⟨hd,he⟩ := mem_sigma.mp hz
        obtain ⟨p,t,u⟩ := (mem_repeats hr).mp hd
        have a : 0 < r/d := Nat.div_pos (Nat.le_of_dvd hr t) p
        obtain ⟨q,f,g⟩ := (mem_repeats a).mp he
        have pq := Nat.mul_pos p q
        exact mem_sigma.mpr ⟨(mem_repeats hr).mpr
          ⟨pq,(Nat.dvd_div_iff_mul_dvd t).mp f,(Nat.dvd_div_iff_mul_dvd u).mp g⟩,
          (mem_repeats pq).mpr ⟨p,Nat.dvd_mul_right _ _,dvd_zero _⟩⟩
      · rintro ⟨d,e⟩ hz ⟨d',e'⟩ _ eq
        have hd := ((mem_repeats hr).mp (mem_sigma.mp hz).1).1
        have l : d=d' := congrArg (fun x : Sigma (fun _ : ℕ => ℕ) => x.2) eq
        subst d'
        have t : d*e=d*e' := congrArg Sigma.fst eq
        rw [Nat.eq_of_mul_eq_mul_left hd t]
      · rintro ⟨k,d⟩ h
        obtain ⟨hk,hd⟩ := mem_sigma.mp h
        obtain ⟨p,t,u⟩ := (mem_repeats hr).mp hk
        obtain ⟨q,z,_⟩ := (mem_repeats p).mp hd
        have x := dvd_trans z t
        have y := dvd_trans z u
        have a := Nat.div_pos (Nat.le_of_dvd hr x) q
        refine ⟨⟨d,k/d⟩,mem_sigma.mpr ⟨(mem_repeats hr).mpr ⟨q,x,y⟩,
          (mem_repeats a).mpr ⟨Nat.div_pos (Nat.le_of_dvd p z) q,
          (Nat.dvd_div_iff_mul_dvd x).mpr ?_,(Nat.dvd_div_iff_mul_dvd y).mpr ?_⟩⟩,?_⟩
        · rwa [Nat.mul_div_cancel' z]
        · rwa [Nat.mul_div_cancel' z]
        · dsimp only;rw [Nat.mul_div_cancel' z]
      · intro z _; rfl
    _ = F r j := by
      have mem : 1 ∈ repeats r j := (mem_repeats hr).mpr ⟨by decide,one_dvd _,one_dvd _⟩
      rw [sum_eq_single_of_mem 1 mem]
      · rw [←sum_mul,divisor_sum _ (by decide), if_pos rfl,one_mul,Nat.div_one,Nat.div_one]
      intro k hk ne
      rw [←sum_mul,divisor_sum _ ((mem_repeats hr).mp hk).1,if_neg ne,zero_mul]

#print axioms divisor_sum
#print axioms inversion

def prim (r j : ℕ) : ℤ := ↑(r*primitiveCount r j)
def signed (r j : ℕ) : ℤ := (-1:ℤ)^j * ↑(r*exponent r j)
def extra (r j : ℕ) : Prop := r%2=0 ∧ j%4=2
instance (r j : ℕ) : Decidable (extra r j) := by unfold extra;infer_instance

theorem signed_parts (r j : ℕ) : signed r j =
    (-1:ℤ)^j*prim r j + if extra r j then 2*prim (r/2) (j/2) else 0 := by
  unfold signed prim extra
  rw [exponent_correct,labelNumber]
  split
  · rename_i h
    rw [neg_one_pow_eq_pow_mod_two, show j%2=0 by omega, pow_zero]
    have z : (r:ℤ)=2*↑(r/2) := by omega
    simp only [Nat.cast_mul, Nat.cast_add, one_mul]
    linarith only [congrArg (fun x : ℤ => x*(primitiveCount (r/2) (j/2):ℤ)) z]
  · simp

theorem doubled (r j : ℕ) (hr : 0<r) :
    (∑ d ∈ repeats r j, if extra (r/d) (j/d) then 2*prim (r/d/2) (j/d/2) else 0) =
    ∑ e ∈ repeats r j, if e%2=0 ∧ (j/e)%2=1 then 2*prim (r/e) (j/e) else 0 := by
  rw [←sum_filter,←sum_filter]
  apply sum_bij (fun d _ => d*2)
  · intro d hd
    obtain ⟨t,z⟩ := mem_filter.mp hd
    obtain ⟨a,b,c⟩ := (mem_repeats hr).mp t
    unfold extra at z
    refine mem_filter.mpr ⟨(mem_repeats hr).mpr ⟨by omega,
      (Nat.dvd_div_iff_mul_dvd b).mp (by omega),
      (Nat.dvd_div_iff_mul_dvd c).mp (by omega)⟩,?_⟩
    rw [←Nat.div_div_eq_div_mul];omega
  · intro d _ e _ eq;omega
  · intro e he
    obtain ⟨t,z⟩ := mem_filter.mp he
    obtain ⟨a,b,c⟩ := (mem_repeats hr).mp t
    have k : e/2*2=e := by omega
    have y : e/2 ∣ e := ⟨2,k.symm⟩
    have i := dvd_trans y b
    have w := dvd_trans y c
    refine ⟨e/2,mem_filter.mpr ⟨(mem_repeats hr).mpr ⟨by omega,i,w⟩,?_⟩,k⟩
    have dr : 2 ∣ r/(e/2) := (Nat.dvd_div_iff_mul_dvd i).mpr (by rwa [k])
    have dj : 2 ∣ j/(e/2) := (Nat.dvd_div_iff_mul_dvd w).mpr (by rwa [k])
    have d : j/(e/2)/2=j/e := by rw [Nat.div_div_eq_div_mul,k]
    unfold extra; omega
  · intro d _;rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul]

theorem signed_relation (r j : ℕ) (hr : 0<r) :
    (-1:ℤ)^j * ↑(r.choose j) = ∑ d ∈ repeats r j, signed (r/d) (j/d) := by
  simp_rw [signed_parts]
  rw [sum_add_distrib,doubled r j hr,←sum_add_distrib,primitive_recurrence hr j,
      Nat.cast_sum,mul_sum]
  apply sum_congr rfl
  intro d hd
  obtain ⟨_,_,dvd⟩ := (mem_repeats hr).mp hd
  change (-1:ℤ)^j * prim (r/d) (j/d) = _
  have z : j%2=d%2*((j/d)%2)%2 := by
    conv => lhs;rw [← Nat.mul_div_cancel' dvd]
    rw [Nat.mul_mod]
  rw [neg_one_pow_eq_pow_mod_two j, neg_one_pow_eq_pow_mod_two (j/d),z]
  have a : d%2=0 ∨ d%2=1 := by omega
  have b : (j/d)%2=0 ∨ (j/d)%2=1 := by omega
  rcases a with a|a <;> rcases b with b|b <;> simp [a,b]
  ring

/-- The exact signed divisor formula used in the analytic proof. -/
theorem label_formula (r j : ℕ) (hr : 0<r) :
    ((r*exponent r j:ℕ):ℤ) =
    ∑ d ∈ repeats r j, mu d * (-1:ℤ)^(j+j/d) * ↑((r/d).choose (j/d)) := by
  have f := inversion signed (fun n k => (-1:ℤ)^k * ↑(n.choose k))
    signed_relation r j hr
  have b := congrArg (fun t : ℤ => (-1:ℤ)^j*t) f
  dsimp only [signed] at b
  rw [mul_sum,←mul_assoc,←mul_pow] at b
  simp only [neg_mul_neg,one_mul,one_pow] at b
  rw [←b]
  apply sum_congr rfl
  intro d _
  rw [pow_add];ring

#print axioms signed_parts
#print axioms doubled
#print axioms signed_relation
#print axioms label_formula
end
end Valley.Divisor
