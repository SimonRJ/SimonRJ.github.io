import SignLaws.HookZeros
import SignLaws.Sup
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The generating function of the hooks

For a cycle type `f` of `n ≥ 1` the hook values `D r n i f` are the
coefficients of `∏ (1-y^m)^{f(m)} / (1-y)`. A finite Fourier sum turns this
into a formula for the values on the cycle types obtained by adding many parts
`1` and `2`.
-/
noncomputable section
open Finset OPAC038 OPAC038.Fermion OPAC038.FrobeniusPoly OPAC038.CycleWeights
open scoped Classical
namespace SignLaws.HookGen
open SignLaws.Hook SignLaws.Sup

variable {r n : ℕ}

def E (r n : ℕ) (f : ProfileFn) (y : ℂ) : ℂ := ∑ i ∈ range (r+1), (D r n i f:ℂ)*y^i

theorem E_add {k : ℕ} (hk : 1 ≤ k) (kn : k < n) (hn : n ≤ r+1) {f : ProfileFn}
    (hf : OPAC038.Profile (n-k) f) (y : ℂ) :
    E r n (CycleWeights.add k f) y = (1-y^k)*E r (n-k) f y := by
  have a : E r n (CycleWeights.add k f) y = E r (n-k) f y -
      ∑ i ∈ range (r+1), if k ≤ i then (D r (n-k) (i-k) f:ℂ)*y^i else 0 := by
    unfold E
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [D_add hk kn.le (by rw [mem_range] at hi; omega) hf]
    split <;> push_cast <;> ring
  have b : (∑ i ∈ range (r+1), if k ≤ i then (D r (n-k) (i-k) f:ℂ)*y^i else 0) =
      y^k*E r (n-k) f y := by
    have kr : k ≤ r+1 := by omega
    unfold E
    rw [← sum_filter]
    have s : (range (r+1)).filter (fun i => k ≤ i) = Ico k (r+1) := by
      ext i; simp only [mem_filter,mem_range,mem_Ico]; omega
    rw [s,sum_Ico_eq_sum_range,mul_sum]
    refine sum_subset_zero_on_sdiff (range_mono (by omega)) (fun i hi => ?_) fun i _ => ?_
    · rw [mem_sdiff,mem_range,mem_range] at hi
      rw [D_out (by omega) (by omega) (by omega)]; simp
    · rw [Nat.add_sub_cancel_left,pow_add]; ring
  rw [a,b]; ring

theorem E_single (hn : 1 ≤ n) (hr : n ≤ r+1) {f : ProfileFn} (hf : OPAC038.Profile (n-n) f) (y : ℂ) :
    (1-y)*E r n (CycleWeights.add n f) y = 1-y^n := by
  have : E r n (CycleWeights.add n f) y = ∑ i ∈ range n, y^i := by
    unfold E
    symm
    refine sum_subset_zero_on_sdiff (range_mono hr) (fun i hi => ?_) fun i hi => ?_
    · rw [mem_sdiff,mem_range,mem_range] at hi
      rw [D_out hn (by omega) (by omega)]; simp
    · rw [mem_range] at hi
      rw [D_add hn le_rfl (by omega) hf,if_neg (by omega),Nat.sub_self,D_zero]; simp
  rw [this,mul_neg_geom_sum]

theorem prod_add {k N : ℕ} (hk : k ∈ Icc 1 N) (f : ProfileFn) (y : ℂ) :
    ∏ m ∈ Icc 1 N, (1-y^m)^(CycleWeights.add k f m) =
      (1-y^k)*∏ m ∈ Icc 1 N, (1-y^m)^f m := by
  rw [← mul_prod_erase _ _ hk,← mul_prod_erase _ (fun m => (1-y^m)^f m) hk]
  have a : CycleWeights.add k f k = f k+1 := by simp [CycleWeights.add,Singletons.put]
  have b : ∏ m ∈ (Icc 1 N).erase k, (1-y^m)^(CycleWeights.add k f m) =
      ∏ m ∈ (Icc 1 N).erase k, (1-y^m)^f m := prod_congr rfl fun m hm => by
    simp [CycleWeights.add,Singletons.put,(mem_erase.mp hm).1]
  rw [a,b,pow_succ]; ring

/-- The product formula. -/
theorem E_prod (hn : 1 ≤ n) (hr : n ≤ r+1) {f : ProfileFn} (hf : OPAC038.Profile n f) (y : ℂ) :
    ∀ N, n ≤ N → (1-y)*E r n f y = ∏ m ∈ Icc 1 N, (1-y^m)^f m := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    intro N hN
    obtain ⟨k,g,k1,kn,hg,rfl⟩ := cases_add hn hf
    rw [prod_add (mem_Icc.mpr ⟨k1,kn.trans hN⟩)]
    rcases kn.eq_or_lt with h|h
    · subst h
      rw [E_single hn hr hg]
      have : ∏ m ∈ Icc 1 N, (1-y^m)^g m = 1 := prod_eq_one fun m hm => by
        rw [hg.2.1 m (by have := (mem_Icc.mp hm).1; omega),pow_zero]
      rw [this,mul_one]
    · rw [E_add k1 h hr hg,← ih (n-k) (by omega) (by omega) (by omega) hg N (by omega)]; ring

/-! ### Adding many parts 1 and 2 -/

def more (a b : ℕ) (f : ProfileFn) : ProfileFn :=
  (CycleWeights.add 1)^[a] ((CycleWeights.add 2)^[b] f)

theorem more_inj (a b : ℕ) : Function.Injective (more a b) :=
  ((add_inj 1).iterate a).comp ((add_inj 2).iterate b)

theorem iter {k : ℕ} (hk : 1 ≤ k) (a : ℕ) {f : ProfileFn} (hf : OPAC038.Profile n f) :
    OPAC038.Profile (n+k*a) ((CycleWeights.add k)^[a] f) := by
  induction a with
  | zero => simpa using hf
  | succ a ih =>
    rw [Function.iterate_succ_apply']
    refine add_profile hk (by rw [mul_add]; omega) ?_
    convert ih using 1; rw [mul_add]; omega

theorem E_iter {k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (a : ℕ) (hr : n+k*a ≤ r+1) {f : ProfileFn}
    (hf : OPAC038.Profile n f) (y : ℂ) :
    E r (n+k*a) ((CycleWeights.add k)^[a] f) y = (1-y^k)^a*E r n f y := by
  induction a with
  | zero => simp
  | succ a ih =>
    have km : k*(a+1) = k*a+k := by ring
    rw [Function.iterate_succ_apply']
    have e : n+k*(a+1)-k = n+k*a := by omega
    have h := E_add (n:=n+k*(a+1)) hk (by omega) hr
      (f:=(CycleWeights.add k)^[a] f) (by rw [e]; exact iter hk a hf) y
    rw [h,e,ih (by omega),pow_succ]; ring

theorem more_profile (a b : ℕ) {f : ProfileFn} (hf : OPAC038.Profile n f) :
    OPAC038.Profile (n+2*b+a) (more a b f) := by
  have := iter le_rfl a (iter (by norm_num : 1 ≤ 2) b hf)
  rwa [one_mul] at this

theorem E_more (hn : 1 ≤ n) (a b : ℕ) (hr : n+2*b+a ≤ r+1) {f : ProfileFn}
    (hf : OPAC038.Profile n f) (y : ℂ) :
    E r (n+2*b+a) (more a b f) y = (1-y)^a*(1-y^2)^b*E r n f y := by
  have h1 := E_iter (r:=r) le_rfl (by omega) a (by rw [one_mul]; exact hr)
    (iter (by norm_num : 1 ≤ 2) b hf) y
  rw [one_mul,pow_one] at h1
  unfold more
  rw [h1,E_iter (by norm_num) hn b (by omega) hf]; ring

/-! ### Fourier inversion -/

def pt (r j : ℕ) : ℂ := Complex.exp ((2*Real.pi*(j/(r+1:ℕ)) : ℝ)*Complex.I)

theorem pt_root (r j : ℕ) : pt r j = Complex.exp (2*Real.pi*Complex.I/(r+1:ℕ))^j := by
  unfold pt; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem pt_ne (r j : ℕ) : pt r j ≠ 0 := Complex.exp_ne_zero _

theorem inversion {i : ℕ} (hi : i ≤ r) (f : ProfileFn) :
    ((r+1:ℕ):ℂ)*(D r n i f:ℂ) = ∑ j ∈ range (r+1), (pt r j)⁻¹^i*E r n f (pt r j) := by
  have z := Complex.isPrimitiveRoot_exp (r+1) (by omega)
  simp_rw [pt_root]
  set ζ := Complex.exp (2*Real.pi*Complex.I/(r+1:ℕ)) with hζ
  have z0 : ζ ≠ 0 := Complex.exp_ne_zero _
  unfold E
  simp_rw [mul_sum]
  rw [sum_comm]
  have inner (l : ℕ) (hl : l ∈ range (r+1)) :
      ∑ j ∈ range (r+1), (ζ^j)⁻¹^i*((D r n l f:ℂ)*(ζ^j)^l) =
        if l = i then ((r+1:ℕ):ℂ)*D r n i f else 0 := by
    have e (j : ℕ) : (ζ^j)⁻¹^i*((D r n l f:ℂ)*(ζ^j)^l) = D r n l f*(ζ^l/ζ^i)^j := by
      rw [inv_pow,div_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,mul_comm i j,mul_comm l j]
      field_simp
    simp_rw [e]
    rw [← mul_sum]
    split_ifs with h
    · subst h
      rw [div_self (pow_ne_zero _ z0)]; simp [mul_comm]
    · have ne : ζ^l/ζ^i ≠ 1 := by
        rw [Ne,div_eq_one_iff_eq (pow_ne_zero _ z0)]
        exact fun q => h (z.pow_inj (mem_range.mp hl) (by omega) q)
      rw [geom_sum_eq ne,div_pow,← pow_mul,← pow_mul,mul_comm l,mul_comm i,pow_mul,pow_mul,
        z.pow_eq_one]
      simp
  rw [sum_congr rfl inner,sum_ite_eq',if_pos (mem_range.mpr (by omega))]

/-- A root of unity different from 1 is not too close to 1. -/
theorem pt_far {j : ℕ} (h : pt r j ≠ 1) : 1 ≤ ((r+1:ℕ):ℝ)*‖1-pt r j‖ := by
  have z := Complex.isPrimitiveRoot_exp (r+1) (by omega)
  have one : pt r j^(r+1) = 1 := by
    rw [pt_root,← pow_mul,mul_comm j,pow_mul,z.pow_eq_one,one_pow]
  have nm : ‖pt r j‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  generalize pt r j = y at *
  have s : ∑ l ∈ range (r+1), y^l = 0 := by
    rw [geom_sum_eq h,one,sub_self,zero_div]
  have t : ((r+1:ℕ):ℂ) = ∑ l ∈ range (r+1), (1-y^l) := by
    rw [sum_sub_distrib,s]; simp
  have b (l : ℕ) (hl : l ∈ range (r+1)) : ‖1-y^l‖ ≤ ((r+1:ℕ):ℝ)*‖1-y‖ := by
    rw [← mul_neg_geom_sum,norm_mul,mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (norm_sum_le _ _).trans ?_
    simp_rw [norm_pow,nm,one_pow]
    rw [sum_const,card_range,nsmul_eq_mul,mul_one]
    exact_mod_cast (mem_range.mp hl).le
  have u := congrArg norm t
  rw [Complex.norm_natCast] at u
  have := u.le.trans ((norm_sum_le _ _).trans (sum_le_sum b))
  rw [sum_const,card_range,nsmul_eq_mul] at this
  have p : (0:ℝ) < ((r+1:ℕ):ℝ) := by positivity
  exact le_of_mul_le_mul_left (by linarith) p

/-- The height of a point of the circle: `sin²(θ/2)`. -/
def ht (y : ℂ) : ℝ := (1-y.re)/2

theorem ht_eq {y : ℂ} (h : ‖y‖ = 1) : (1-y)^2 = -4*y*(ht y:ℂ) := by
  have q : y.re*y.re+y.im*y.im = 1 := by
    have := Complex.normSq_eq_norm_sq y
    rwa [h,one_pow,Complex.normSq_apply] at this
  apply Complex.ext
  · simp [sq,ht]; nlinarith
  · simp [sq,ht]; ring

theorem ht_nonneg {y : ℂ} (h : ‖y‖ = 1) : 0 ≤ ht y ∧ ht y ≤ 1 := by
  have := (abs_le.mp ((Complex.abs_re_le_norm y).trans h.le))
  unfold ht; constructor <;> linarith

/-- **The values on the cycle types with many parts 1 and 2.** -/
theorem representation {n₀ i₀ k₀ m₀ : ℕ} (hn : 1 ≤ n₀) (hr : n₀ ≤ r+1) (hk : 1 ≤ k₀) (hm : 1 ≤ m₀)
    {f : ProfileFn} (hf : OPAC038.Profile n₀ f) {S : ℝ}
    (hS : ∀ β : ℝ, ∏ m ∈ Icc 1 n₀, unit (m*β)^f m ≤ S) :
    ∃ (J : Finset ℕ) (c v w : ℕ → ℝ), (∀ j ∈ J, (0 < v j ∧ v j ≤ 1) ∧ 0 < w j ∧ w j ≤ 1) ∧
      ∑ j ∈ J, |c j| ≤ ((r+1:ℕ):ℝ)*S ∧
      ∀ a b : ℕ, n₀+2*(2*(m₀+b))+2*(k₀+a) ≤ r+1 → i₀+a+2*b ≤ r →
        (D r (n₀+2*(2*(m₀+b))+2*(k₀+a)) (i₀+a+2*b) (more (2*(k₀+a)) (2*(m₀+b)) f) : ℝ) =
          (-4)^(k₀+a+(m₀+b))*∑ j ∈ J, c j*v j^(k₀+a)*w j^(m₀+b) := by
  have S0 : 0 ≤ S := (prod_nonneg fun m _ => pow_nonneg (norm_nonneg _) _).trans (hS 0)
  have R0 : (0:ℝ) < ((r+1:ℕ):ℝ) := by positivity
  have R0' : ((r+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast R0.ne'
  let y (j : ℕ) := pt r j
  have nm (j : ℕ) : ‖y j‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have nm2 (j : ℕ) : ‖y j^2‖ = 1 := by rw [norm_pow,nm,one_pow]
  let C (j : ℕ) : ℂ := (y j)⁻¹^i₀*(y j)^(k₀+2*m₀)*E r n₀ f (y j)/((r+1:ℕ):ℂ)
  let v (j : ℕ) := ht (y j)
  let w (j : ℕ) := ht (y j^2)
  let J := (range (r+1)).filter fun j => 0 < v j ∧ 0 < w j
  refine ⟨J,fun j => (C j).re,v,w,fun j hj => ?_,?_,fun a b h1 h2 => ?_⟩
  · obtain ⟨_,a,b⟩ := mem_filter.mp hj
    exact ⟨⟨a,(ht_nonneg (nm j)).2⟩,b,(ht_nonneg (nm2 j)).2⟩
  · have each : ∀ j ∈ J, |(C j).re| ≤ S := by
      intro j hj
      obtain ⟨_,a,_⟩ := mem_filter.mp hj
      have ne : y j ≠ 1 := by
        intro q; simp only [v,q,ht,Complex.one_re] at a; norm_num at a
      have far := pt_far ne
      refine (Complex.abs_re_le_norm _).trans ?_
      have e : ‖C j‖ = ‖E r n₀ f (y j)‖/((r+1:ℕ):ℝ) := by
        simp only [C]
        rw [norm_div,norm_mul,norm_mul,norm_pow,norm_pow,norm_inv,nm,Complex.norm_natCast]
        simp
      have pr := congrArg norm (E_prod (r:=r) hn hr hf (y j) n₀ le_rfl)
      rw [norm_mul,norm_prod] at pr
      have u : ∏ m ∈ Icc 1 n₀, ‖(1-y j^m)^f m‖ = ∏ m ∈ Icc 1 n₀, unit (m*(j/(r+1:ℕ)))^f m := by
        refine prod_congr rfl fun m _ => ?_
        rw [norm_pow]; congr 2
        simp only [y,pt]; rw [← Complex.exp_nat_mul]; congr 2; push_cast; ring
      rw [u] at pr
      have := pr.le.trans (hS _)
      rw [e,div_le_iff₀ R0]
      have := mul_le_mul_of_nonneg_right far (norm_nonneg (E r n₀ f (y j)))
      have := mul_le_mul_of_nonneg_left (pr.le.trans (hS _)) R0.le
      change 1*‖E r n₀ f (y j)‖ ≤ ((r+1:ℕ):ℝ)*‖1-y j‖*‖E r n₀ f (y j)‖ at *
      linarith
    refine (sum_le_sum each).trans ?_
    rw [sum_const,nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ S0
    exact_mod_cast (card_filter_le _ _).trans (card_range _).le
  · have inv := inversion (r:=r) (n:=n₀+2*(2*(m₀+b))+2*(k₀+a)) h2 (more (2*(k₀+a)) (2*(m₀+b)) f)
    have term (j : ℕ) : (pt r j)⁻¹^(i₀+a+2*b)*
        E r (n₀+2*(2*(m₀+b))+2*(k₀+a)) (more (2*(k₀+a)) (2*(m₀+b)) f) (pt r j) =
        ((r+1:ℕ):ℂ)*((((-4)^(k₀+a+(m₀+b))*(v j^(k₀+a)*w j^(m₀+b)) : ℝ):ℂ)*C j) := by
      rw [E_more hn _ _ h1 hf]
      have y0 := pt_ne r j
      change (y j)⁻¹^(i₀+a+2*b)*((1-y j)^(2*(k₀+a))*(1-y j^2)^(2*(m₀+b))*E r n₀ f (y j)) = _
      rw [pow_mul (1-y j),pow_mul (1-y j^2),ht_eq (nm j),ht_eq (nm2 j)]
      simp only [C]
      push_cast
      have R1 : (r:ℂ)+1 ≠ 0 := by exact_mod_cast R0'
      rw [mul_div_assoc',mul_div_assoc',mul_div_cancel_left₀ _ R1]
      have p : (y j)⁻¹^(i₀+a+2*b)*((-4*y j*(v j:ℂ))^(k₀+a)*(-4*y j^2*(w j:ℂ))^(m₀+b)) =
          (-4)^(k₀+a+(m₀+b))*((v j:ℂ)^(k₀+a)*(w j:ℂ)^(m₀+b))*((y j)⁻¹^i₀*(y j)^(k₀+2*m₀)) := by
        have q : y j ≠ 0 := y0
        have s : (y j)⁻¹^(i₀+a+2*b)*(y j^(k₀+a)*(y j^2)^(m₀+b)) = (y j)⁻¹^i₀*(y j)^(k₀+2*m₀) := by
          rw [inv_pow,inv_pow]
          field_simp
          ring
        rw [← s,mul_pow,mul_pow,mul_pow,mul_pow,pow_add (-4:ℂ)]; ring
      linear_combination E r n₀ f (y j)*p
    simp_rw [term] at inv
    rw [← mul_sum] at inv
    have inv := mul_left_cancel₀ R0' inv
    have re := congrArg Complex.re inv
    rw [Complex.re_sum,Complex.intCast_re] at re
    simp_rw [Complex.re_ofReal_mul] at re
    rw [re,mul_sum]
    symm
    refine sum_subset_zero_on_sdiff (filter_subset _ _) (fun j hj => ?_) fun j _ => by ring
    obtain ⟨q1,q2⟩ := mem_sdiff.mp hj
    have : v j = 0 ∨ w j = 0 := by
      rcases (ht_nonneg (nm j)).1.eq_or_lt with h|h
      · exact Or.inl h.symm
      rcases (ht_nonneg (nm2 j)).1.eq_or_lt with h'|h'
      · exact Or.inr h'.symm
      exact absurd (mem_filter.mpr ⟨q1,h,h'⟩) q2
    rcases this with h|h <;> rw [h]
    · rw [zero_pow (by omega : k₀+a ≠ 0)]; simp
    · rw [zero_pow (by omega : m₀+b ≠ 0)]; simp

end SignLaws.HookGen
