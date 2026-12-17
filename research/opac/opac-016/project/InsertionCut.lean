import FinalCut

/-! Insertion and the smaller cut for minimal failures. The odd mass estimate
uses a discrete majorant for the lower-order term instead of a harmonic sum.
The insertion estimates and moment bounds remain explicit inputs. -/
namespace InsertionCut
open Finset FinalCut AllBands Through32
set_option maxHeartbeats 1500000

def spanWidth (n : ℕ → ℕ) (r : ℕ) :=
  if r%2 = 1 then (r-3)*n r else (r-4)*n r+1

def maximum (S T : ℕ) := 10000*S*T

def limit (S T : ℕ) := maximum S T ^ 2

theorem even_mass (A : Finset ℕ) (n : ℕ → ℕ) (D : ℕ)
    (info : ∀ r ∈ A, r%2 = 0 ∧ 18 ≤ r ∧ 41 ≤ n r ∧ spanWidth n r ≤ D) :
    82*14*mass n A ≤ 18*D^2 := by
  have b : ∀ r ∈ A, 41*(r-4) ≤ D ∧ 14*(r*n r) ≤ 18*D := by
    intro r hr
    obtain ⟨even,large,t,w⟩ := info r hr
    unfold spanWidth at w
    rw [if_neg (by omega)] at w
    have u := Nat.mul_le_mul_left (r-4) t
    have v := Nat.mul_le_mul_right (n r) large
    constructor
    · omega
    rw [Nat.sub_mul] at w
    omega
  have c : A.card ≤ D/82 := by
    have y : A.card ≤ (range (D/82)).card := by
      apply card_le_card_of_injOn (fun r => (r-6)/2)
      · intro r hr
        have h := b r hr
        have t := info r hr
        rw [mem_range]
        omega
      · intro i hi j hj eq
        have p := info i hi
        have q := info j hj
        dsimp at eq
        omega
    rwa [card_range] at y
  have z : 82*A.card ≤ D := by omega
  have v := sum_le_card_nsmul A (fun r => 14*(r*n r)) (18*D) (fun r hr => (b r hr).2)
  rw [←mul_sum,smul_eq_mul] at v
  unfold mass
  linarith only [v,Nat.mul_le_mul_right D z]

private theorem staircase (k : ℕ) :
    ∑ i ∈ range k, (2*(i+1)+3) = k*k+4*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih]
    ring

private theorem levelBound (A : Finset ℕ) (k D : ℕ)
    (info : ∀ r ∈ A, r%2=1 ∧ 13 ≤ r ∧ (r-3)*k ≤ D) (hk : 0 < k) :
    (∑ r ∈ A, r) ≤ (D/(2*k))^2 + 4*(D/(2*k)) := by
  let t := D/(2*k)
  have sub : A.image (fun r => (r-5)/2) ⊆ range t := by
    intro i hi
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
    obtain ⟨o,b,x⟩ := info r hr
    rw [mem_range, ←Nat.succ_le_iff]
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*k)).2
    rw [←mul_assoc,show ((r-5)/2).succ*2 = r-3 by omega]
    exact x
  have inj : Set.InjOn (fun r => (r-5)/2) ↑A := by
    intro i hi j hj eq
    have h := info i hi
    have u := info j hj
    dsimp at eq
    omega
  have v := sum_le_sum_of_subset_of_nonneg (f:=fun i => 2*(i+1)+3) sub
    (fun _ _ _ => Nat.zero_le _)
  rw [sum_image inj,staircase] at v
  rw [pow_two]
  refine le_trans ?_ v
  apply sum_le_sum
  intro i hi
  have h := info i hi
  omega

private theorem smooth_bound (D k : ℕ) (hk : 0 < k) :
    (((D/(2*k))^2+4*(D/(2*k)) : ℕ) : ℚ) ≤
    (257/1024)*(D:ℚ)^2 / (k:ℚ)^2 + 1024 := by
  let t := D/(2*k)
  have a : (2*(k:ℚ))*(t:ℚ) ≤ (D:ℚ) := by
    exact_mod_cast Nat.mul_div_le D (2*k)
  have b := pow_le_pow_left₀ (by positivity) a 2
  have hp : 0 < (k:ℚ)^2 := by positivity
  have c : (t:ℚ)^2 ≤ (D:ℚ)^2 / (4*(k:ℚ)^2) := by
    apply (le_div_iff₀ (by positivity)).2
    linarith only [b]
  have q : (257/256)*((t:ℚ)^2) ≤ (257/1024)*(D:ℚ)^2 / (k:ℚ)^2 := by
    apply (le_div_iff₀ hp).2
    linarith only [b]
  change (((t^2+4*t:ℕ):ℚ)) ≤ _
  push_cast
  linarith only [q,sq_nonneg ((t:ℚ)-512)]

private theorem square_step (x : ℚ) (h : 2 ≤ x) :
    1/x^2 ≤ 2/(2*x-1)-2/(2*x+1) := by
  have a : 0 < 2*x-1 := by linarith
  have b : 0 < 2*x+1 := by linarith
  have c : 0 < x^2 := pow_pos (by linarith : 0 < x) 2
  rw [div_sub_div _ _ a.ne' b.ne']
  apply (div_le_div_iff₀ c (mul_pos a b)).2
  linarith

private theorem square_sum (n : ℕ) :
    (∑ i ∈ range n, 1 / ((i:ℚ)+3)^2) ≤ 2/5 - 2/(2*(n:ℚ)+5) := by
  induction n with
  | zero => norm_num
  | succ i ih =>
    rw [sum_range_succ,Nat.cast_succ]
    have p := square_step ((i:ℚ)+3) (by linarith only [Nat.cast_nonneg (α:=ℚ) i])
    rw [show 2*((i:ℚ)+3)-1=2*(i:ℚ)+5 by ring,
        show 2*((i:ℚ)+3)+1=2*((i:ℚ)+1)+5 by ring] at p
    linarith only [ih,p]

private theorem squares (n : ℕ) (h : 2 ≤ n) :
    (∑ i ∈ range n, 1 / ((max 2 (i+1) : ℕ) : ℚ)^2) ≤ 9/10 := by
  let u := n-2
  rw [show n=u+1+1 by omega, sum_range_succ', sum_range_succ']
  simp only [show max 2 (0+1) = 2 by decide,show max 2 (0+1+1)=2 by decide,Nat.cast_ofNat]
  have hsum : (∑ i ∈ range u, 1 / ((max 2 (i+1+1+1) : ℕ) : ℚ)^2) =
      ∑ i ∈ range u, 1 / ((i:ℚ)+3)^2 := by
    apply sum_congr rfl
    intro i _
    rw [max_eq_right (by omega),show i+1+1+1=i+3 by omega]
    push_cast
    rfl
  rw [hsum]
  linarith only [square_sum u, (show 0 ≤ 2/(2*(u:ℚ)+5) by exact div_nonneg (by norm_num) (by positivity))]

theorem odd_mass (A : Finset ℕ) (n : ℕ → ℕ) (D : ℕ) (hd : 100000 ≤ D)
    (info : ∀ r ∈ A, r%2 = 1 ∧ 13 ≤ r ∧ 2 ≤ n r ∧ spanWidth n r ≤ D) :
    1000*mass n A ≤ 227*D^2 := by
  let N := D/10
  have bound : ∀ r ∈ A, (r-3)*n r ≤ D ∧ n r ≤ N := by
    intro r hr
    obtain ⟨o,l,_,w⟩ := info r hr
    unfold spanWidth at w
    rw [if_pos o] at w
    have b := Nat.mul_le_mul_right (n r) (show 10 ≤ r-3 by omega)
    unfold N
    omega
  let V := fun i : ℕ => A.filter (fun r => i<n r)
  have b : mass n A = ∑ i ∈ range N, ∑ r ∈ V i, r := by
    unfold V mass
    simp_rw [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro r hr
    have h : (range N).filter (fun i => i < n r) = range (n r) := by
      ext i
      have v := bound r hr
      simp
      omega
    rw [←sum_filter,h,sum_const,card_range,smul_eq_mul,mul_comm]
  have lvl (i : ℕ) : ((∑ r ∈ V i, r : ℕ):ℚ) ≤
      (257/1024)*(D:ℚ)^2 / ((max 2 (i+1) : ℕ) : ℚ)^2 + 1024 := by
    refine le_trans ?_ (smooth_bound D (max 2 (i+1)) (by omega))
    apply Nat.cast_le.mpr
    apply levelBound
    · intro r hr
      obtain ⟨mem,hi⟩ := mem_filter.mp hr
      obtain ⟨o,l,t,_⟩ := info r mem
      exact ⟨o,l,le_trans (Nat.mul_le_mul_left _ (max_le t hi)) (bound r mem).1⟩
    · omega
  have main : (mass n A : ℚ) ≤
      (257/1024)*(D:ℚ)^2 * (9/10) + (N:ℚ)*1024 := by
    rw [b,Nat.cast_sum]
    refine le_trans (sum_le_sum (fun i _ => lvl i)) ?_
    rw [sum_add_distrib, sum_const,nsmul_eq_mul,card_range]
    apply add_le_add_right
    have q := mul_le_mul_of_nonneg_left (squares N (by unfold N; omega))
      (show 0 ≤ (257/1024:ℚ)*(D:ℚ)^2 by exact mul_nonneg (by norm_num) (sq_nonneg _))
    refine le_trans ?_ q
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [←mul_div_assoc,mul_one]
  have dn : 10*(N:ℚ) ≤ (D:ℚ) := by exact_mod_cast Nat.mul_div_le D 10
  have dd : (100000:ℚ) ≤ (D:ℚ) := by exact_mod_cast hd
  have finish : (1000:ℚ)*(mass n A:ℚ) ≤ 227*(D:ℚ)^2 := by
    linarith only [main,dn,mul_le_mul_of_nonneg_left dd (Nat.cast_nonneg (α:=ℚ) D),
      sq_nonneg (D:ℚ)]
  exact_mod_cast finish

/-- tau is the integer ceiling of the logarithmic bound. The sequence and
moment hypotheses remain external. The two mass estimates are proved here. -/
structure Assumptions (S : ℕ) (tau : ℕ → ℕ) (m : Rows) (n : ℕ → ℕ)
    (Bad : Finset ℕ → Prop) : Prop where
  big : 41 ≤ S
  tauBound : 13 ≤ tau S
  monotone : ∀ s, 41 ≤ s → s ≤ S → tau s ≤ tau S
  nonempty : ∀ A, FinalCut.Minimal Bad A → (rest A).Nonempty
  remove : ∀ A, FinalCut.Minimal Bad A → ∀ r ∈ rest A,
    13 ≤ r ∧ 2 ≤ n r ∧ (r%2=0 → 18 ≤ r ∧ ¬Required m r (n r))
  known : ∀ r, 13 ≤ r → 2 ≤ n r → ¬Required m r (n r) → 41 ≤ n r ∧ n r ≤ S
  five : ∀ A, FinalCut.Minimal Bad A → 2*fives n A ≤ mass n (rest A)+1
  moments : ∀ A, FinalCut.Minimal Bad A → ∀ r ∈ rest A,
    (∀ x ∈ rest A, spanWidth n x ≤ spanWidth n r) →
    let D := spanWidth n r
    let d := (D : ℚ)
    100000 ≤ D →
    ∃ v : ℚ, v ≤ 3*(mass n (odds A):ℚ) + d^2/256 +
                      4*(mass n (evens A):ℚ) + d^2/6144 ∧
      (Required m r (n r) → (4/5)*((d-2)^2-1) ≤ v) ∧
      (¬Required m r (n r) → 10000*tau (n r) ≤ r →
        (4/5)*((d-243*((n r:ℚ)*tau (n r))+1)^2-1) ≤ v)

variable {S : ℕ} {tau : ℕ → ℕ} {m : Rows} {n : ℕ → ℕ} {Bad : Finset ℕ → Prop}
    {A : Finset ℕ}

theorem masses (h : Assumptions S tau m n Bad) (b : FinalCut.Minimal Bad A) (D : ℕ)
    (hd : 100000 ≤ D) (top : ∀ x ∈ rest A, spanWidth n x ≤ D) :
    1000*mass n (odds A) ≤ 227*D^2 ∧ 82*14*mass n (evens A) ≤ 18*D^2 ∧
      4*mass n (rest A) ≤ D^2 := by
  have o := odd_mass (odds A) n D hd (by
    intro r hr
    obtain ⟨p,par⟩ := mem_filter.mp hr
    obtain ⟨a,t,_⟩ := h.remove A b r p
    exact ⟨par,a,t,top r p⟩)
  have e := even_mass (evens A) n D (by
    intro r hr
    obtain ⟨p,par⟩ := mem_filter.mp hr
    obtain ⟨a,t,u⟩ := h.remove A b r p
    have even : r%2 = 0 := by omega
    exact ⟨even,(u even).1,(h.known r a t (u even).2).1,top r p⟩)
  exact ⟨o,e,by rw [restSplit]; omega⟩

theorem variance_obstruction (D : ℕ) (o e : ℕ) (v j : ℚ)
    (hd : 100000 ≤ D) (ho : 1000*o ≤ 227*D^2) (he : 82*14*e ≤ 18*D^2)
    (upper : v ≤ 3*(o:ℚ) + (D:ℚ)^2/256 + 4*(e:ℚ) + (D:ℚ)^2/6144)
    (range : (975/1000)*(D:ℚ) ≤ j)
    (lower : (4/5)*(j^2-1) ≤ v) : False := by
  have a : 1000*(o:ℚ) ≤ 227*(D:ℚ)^2 := by exact_mod_cast ho
  have z : 82*14*(e:ℚ) ≤ 18*(D:ℚ)^2 := by exact_mod_cast he
  have d : (100000:ℚ) ≤ (D:ℚ) := by exact_mod_cast hd
  have q := pow_le_pow_left₀ (show 0 ≤ (975/1000:ℚ)*(D:ℚ) by
    exact mul_nonneg (by norm_num) (by positivity)) range 2
  have u := pow_le_pow_left₀ (by norm_num) d 2
  linarith only [q,u,lower,upper,a,z]

theorem largeTop (h : Assumptions S tau m n Bad) (b : FinalCut.Minimal Bad A)
    (r : ℕ) (hr : r ∈ rest A) (top : ∀ x ∈ rest A, spanWidth n x ≤ spanWidth n r)
    (big : 100000 ≤ spanWidth n r) :
    ¬Required m r (n r) ∧ r < 10000*tau (n r) := by
  obtain ⟨o,e,_⟩ := masses h b _ big top
  obtain ⟨v,u,p,q⟩ := h.moments A b r hr top big
  have dv : (100000:ℚ) ≤ (spanWidth n r:ℚ) := by exact_mod_cast big
  have bad : ¬Required m r (n r) := by
    intro t
    exact variance_obstruction _ _ _ v _ big o e u (by linarith only [dv]) (p t)
  refine ⟨bad,lt_of_not_ge ?_⟩
  intro t
  have lo : (r-4)*n r ≤ spanWidth n r := by
    unfold spanWidth
    split
    · exact Nat.mul_le_mul_right _ (by omega)
    omega
  have a := Nat.mul_le_mul_right (n r) t
  have val : 40*(243*(n r * tau (n r))) ≤ spanWidth n r := by
    rw [mul_assoc,mul_comm (tau (n r))] at a
    rw [Nat.sub_mul] at lo
    by_cases z : tau (n r) = 0
    · simp [z]
    have extra := Nat.mul_le_mul_left (n r) (show 1 ≤ tau (n r) by omega)
    omega
  have k : 40*(243*((n r:ℚ)*tau (n r))) ≤ (spanWidth n r:ℚ) := by exact_mod_cast val
  exact variance_obstruction _ _ _ v _ big o e u (by linarith only [k]) (q bad t)

theorem minimalWeight (h : Assumptions S tau m n Bad) (b : FinalCut.Minimal Bad A) :
    mass n A < limit S (tau S) := by
  obtain ⟨r,hr,top⟩ := exists_max_image (rest A) (spanWidth n) (h.nonempty A b)
  have big : 100000 ≤ maximum S (tau S) := by
    have p := Nat.mul_le_mul h.big h.tauBound
    unfold maximum
    rw [mul_assoc]
    omega
  have bound : spanWidth n r ≤ maximum S (tau S) := by
    by_cases a : 100000 ≤ spanWidth n r
    · obtain ⟨bad,c⟩ := largeTop h b r hr top a
      obtain ⟨u,t,_⟩ := h.remove _ b r hr
      obtain ⟨l,g⟩ := h.known _ u t bad
      have cap := Nat.mul_le_mul c.le g
      have y := Nat.mul_le_mul_right S (h.monotone _ l g)
      have z : spanWidth n r ≤ r*n r := by
        unfold spanWidth
        split
        · exact Nat.mul_le_mul_right _ (by omega)
        have tt := Nat.mul_le_mul_right (n r) u
        rw [Nat.sub_mul]
        omega
      refine z.trans (cap.trans ?_)
      unfold maximum
      rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm S]
      exact Nat.mul_le_mul_left _ y
    omega
  obtain ⟨_,_,g⟩ := masses h b _ big (fun i hi => (top i hi).trans bound)
  have f := h.five A b
  have z := Nat.pow_le_pow_left big 2
  rw [totalSplit]
  unfold limit
  omega

theorem witness (h : Assumptions S tau m n Bad) (b : Bad A) :
    ∃ B ⊆ A, Bad B ∧ mass n B < limit S (tau S) := by
  obtain ⟨B,sub,minimal⟩ := FinalCut.descent Bad A b
  exact ⟨B,sub,minimal.1,minimalWeight h minimal⟩

theorem entries (h : Assumptions S tau m n Bad) (b : FinalCut.Minimal Bad A)
    (r : ℕ) (hr : r ∈ A) : r < limit S (tau S) ∧ n r < limit S (tau S) := by
  have t : r*n r ≤ mass n A :=
    single_le_sum (f := fun i => i*n i) (fun _ _ => Nat.zero_le _) hr
  have l := t.trans_lt (minimalWeight h b)
  by_cases f : r = 5
  · subst r
    have u := Nat.mul_le_mul h.big h.tauBound
    have v : 100000 ≤ maximum S (tau S) := by unfold maximum; rw [mul_assoc]; omega
    have p := Nat.pow_le_pow_left v 2
    unfold limit at *
    omega
  obtain ⟨u,v,_⟩ := h.remove _ b r (mem_filter.mpr ⟨hr,f⟩)
  have a := Nat.mul_le_mul_left r v
  have d := Nat.mul_le_mul_right (n r) u
  omega

theorem finiteDomain {Fails : (ℕ → ℕ) → Finset ℕ → Prop}
    (rules : ∀ n, Assumptions S tau m n (Fails n))
    (locality : ∀ n n' A, (∀ r ∈ A, n r = n' r) → Fails n A → Fails n' A)
    (tests : let N := limit S (tau S)
             ∀ v : Fin N → Fin N, ∀ B ⊆ range N, mass (extend v) B < N → ¬ Fails (extend v) B) :
    ∀ n A, ¬ Fails n A := by
  intro n A bad
  obtain ⟨B,_,b⟩ := FinalCut.descent _ _ bad
  have p := entries (rules n) b
  let v : Fin (limit S (tau S)) → Fin (limit S (tau S)) :=
    fun i => ⟨n i % limit S (tau S), Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
  have eq : ∀ r ∈ B, n r = extend v r := by
    intro r hr
    unfold extend
    rw [dif_pos (p r hr).1]
    exact (Nat.mod_eq_of_lt (p r hr).2).symm
  have e : mass (extend v) B = mass n B := by
    apply sum_congr rfl
    intro r hr
    rw [eq r hr]
  apply tests v B (fun r hr => mem_range.mpr (p r hr).1) _ (locality _ _ _ eq b.1)
  rw [e]
  exact minimalWeight (rules n) b

#print axioms even_mass
#print axioms odd_mass
#print axioms variance_obstruction
#print axioms largeTop
#print axioms minimalWeight
#print axioms witness
#print axioms entries
#print axioms finiteDomain
end InsertionCut
