import SignLaws.LongWeight
import SignLaws.LongMove

/-!
# The leading hook

If one excited place lies clearly further from the middle than all others, then its hook
dominates the sum, and the sign of the sum is a parity.
-/
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace SignLaws.Long
open OPAC038 OPAC038.Tilt.ExactDegree

/-- The distance of a place from the middle. -/
def dst (n i : ℕ) : ℤ := if n ≤ i then (i:ℤ)-n else n-1-i

theorem dst_site (n i : ℕ) : |site n i| = dst n i + 1/2 := by
  rw [← turn_site]
  unfold turn dst site
  split_ifs <;> push_cast <;> ring

theorem dst_nonneg (n i : ℕ) : 0 ≤ dst n i := by unfold dst; split_ifs <;> omega

/-- The other end of the hook at an excited place. -/
def mate (n k i : ℕ) : ℕ := if n ≤ i then i-k else i+k

/-- The places inside the hook. -/
def inside (n k i : ℕ) : Finset ℕ := if n ≤ i then Ioo (i-k) i else Ioo i (i+k)

/-- A leading place. -/
structure Lead (n k E i : ℕ) (B : Finset ℕ) : Prop where
  exc : exc n i B
  far : ∀ j, j ≠ i → Long.exc n j B → dst n j + E ≤ dst n i
  free : ¬ Long.exc n (mate n k i) B

/-- The sign given by a leading place. -/
def sign (n k i : ℕ) (B : Finset ℕ) : ℝ :=
  (if n ≤ i then 1 else (-1)^(k-1)) * (-1)^((inside n k i).filter fun j => exc n j B).card

theorem prod_sign {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    ∏ i ∈ s, f i = (-1)^(s.filter fun i => f i < 0).card * |∏ i ∈ s, f i| := by
  rw [abs_prod,← prod_const,prod_filter,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [abs_of_neg h]; ring
  · rw [abs_of_nonneg (not_lt.mp h)]; ring

theorem hook_sign {B : Finset ℕ} {k x : ℕ} (hkx : k ≤ x) (h : x-k ∉ B) :
    hook B k x = (-1)^(B.filter fun y => x-k < y ∧ y < x).card * |hook B k x| := by
  have e : (B.erase x).filter (fun y : ℕ => ((x:ℝ)-k-y)/((x:ℝ)-y) < 0) =
      B.filter fun y => x-k < y ∧ y < x := by
    ext y
    rw [mem_filter,mem_filter,mem_erase]
    have cast : ((x-k:ℕ):ℝ) = x-k := Nat.cast_sub hkx
    rw [← cast]
    constructor
    · rintro ⟨⟨a,b⟩,c⟩
      refine ⟨b,?_⟩
      rcases div_neg_iff.mp c with ⟨u,v⟩|⟨u,v⟩
      · have u : (y:ℝ) < ((x-k:ℕ):ℝ) := by linarith
        have v : (x:ℝ) < y := by linarith
        have u : y < x-k := by exact_mod_cast u
        have v : x < y := by exact_mod_cast v
        omega
      · have u : ((x-k:ℕ):ℝ) < y := by linarith
        have v : (y:ℝ) < x := by linarith
        exact ⟨by exact_mod_cast u,by exact_mod_cast v⟩
    · rintro ⟨b,u,v⟩
      refine ⟨⟨v.ne,b⟩,div_neg_of_neg_of_pos ?_ ?_⟩
      · rw [sub_neg]; exact_mod_cast u
      · rw [sub_pos]; exact_mod_cast v
  unfold hook
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (x.descFactorial k)),
    prod_sign (B.erase x),e,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_abs]
  ring

theorem lead_main : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ B ∈ beads n n, ¬ wild n B →
    ∀ k E i : ℕ, 0 < k → 0 < E → Lead n k E i B →
      2*(lengthScale n:ℤ)+k+E ≤ dst n i →
      4*(n:ℝ)^(3/8:ℝ) + 2 + log (2*n) ≤ c*(E*k)/dst n i →
      0 < sign n k i B * ∑ x ∈ B, hook B k x := by
  obtain ⟨c,hc,gain⟩ := H_gain
  refine ⟨c,hc,?_⟩
  have big : ∀ᶠ n : ℕ in atTop, 2*lengthScale n < n := by
    filter_upwards [Limit.grow_sqrt.eventually_gt_atTop 8,eventually_gt_atTop 0] with n h hn
    have np : (0:ℝ) < n := by exact_mod_cast hn
    have l4 : (lengthScale n:ℝ) ≤ 4*√n := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,sq_sqrt np.le]
      have : (lengthScale n:ℝ)^2 ≤ 16*n := by exact_mod_cast length_sq n
      linarith
    have : 2*(lengthScale n:ℝ) < n := by
      calc _ ≤ 8*√(n:ℝ) := by linarith
        _ < √(n:ℝ)*√n := mul_lt_mul_of_pos_right h (by linarith)
        _ = n := Real.mul_self_sqrt np.le
    exact_mod_cast this
  filter_upwards [hook_mean,big,eventually_gt_atTop 0] with n hm hbig hn B hB hw k E i hk hE ld h1 h2
  have hL := length_positive hn
  set L := lengthScale n
  have np : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨le,lf,lm⟩ := ld
  -- the bead of the leading hook
  obtain ⟨x,hx,hkx,hxk,hH,only,sg⟩ : ∃ x ∈ B, k ≤ x ∧ x-k ∉ B ∧
      H L n k ((x:ℤ)-n) = H L n k (dst n i) ∧
      (∀ y ∈ B, y ≠ x → k ≤ y → y-k ∉ B → y ≠ i ∧ y-k ≠ i) ∧
      sign n k i B = (-1)^(B.filter fun y => x-k < y ∧ y < x).card := by
    unfold Long.exc at le
    unfold mate at lm
    unfold dst at h1
    unfold sign inside
    by_cases t : n ≤ i
    · rw [if_pos t] at le lm h1
      unfold Long.exc at lm
      rw [if_pos (by omega)] at lm
      refine ⟨i,le,by omega,lm,by unfold dst; rw [if_pos t],fun y hy ne hky hyk => ⟨ne,?_⟩,?_⟩
      · rintro rfl; exact hyk le
      · rw [if_pos t,if_pos t,one_mul]
        congr 2
        ext y
        simp only [mem_filter,mem_Ioo]
        unfold Long.exc
        constructor
        · rintro ⟨a,b⟩; rw [if_pos (by omega)] at b; exact ⟨b,a⟩
        · rintro ⟨b,a⟩; exact ⟨a,by rw [if_pos (by omega)]; exact b⟩
    · rw [if_neg t] at le lm h1
      unfold Long.exc at lm
      rw [if_neg (by omega),not_not] at lm
      refine ⟨i+k,lm,by omega,by rwa [Nat.add_sub_cancel],?_,fun y hy ne hky hyk => ⟨?_,?_⟩,?_⟩
      · rw [← H_mirror]
        congr 1
        unfold dst; rw [if_neg t]; push_cast; ring
      · rintro rfl; exact le hy
      · intro e; exact ne (by omega)
      · rw [if_neg t,if_neg t,Nat.add_sub_cancel]
        have a := filter_card_add_filter_neg_card_eq_card (s:=Ioo i (i+k)) (fun j => exc n j B)
        have b : (Ioo i (i+k)).filter (fun j => ¬ exc n j B) =
            B.filter fun y => i < y ∧ y < i+k := by
          ext y
          simp only [mem_filter,mem_Ioo]
          unfold Long.exc
          constructor
          · rintro ⟨a,b⟩; rw [if_neg (by omega),not_not] at b; exact ⟨b,a⟩
          · rintro ⟨b,a⟩; exact ⟨a,by rw [if_neg (by omega),not_not]; exact b⟩
        rw [b,Nat.card_Ioo] at a
        rw [show k-1 = i+k-i-1 by omega,← a,← pow_add]
        generalize (B.filter fun y => i < y ∧ y < i+k).card = u
        generalize ((Ioo i (i+k)).filter fun j => exc n j B).card = v
        rw [show v+u+v = 2*v+u by ring,pow_add,pow_mul]; simp
  have nz := (hook_size hk hx hkx hxk).1
  have hp : 0 < |hook B k x| := abs_pos.mpr nz
  have mx := abs_le.mp (hm B hB hw k x hk hx hkx hxk)
  -- all other hooks are small
  have small (y : ℕ) (hy : y ∈ B) (ne : y ≠ x) : |hook B k y| ≤ 1/(2*n)*|hook B k x| := by
    by_cases q : k ≤ y ∧ y-k ∉ B
    swap
    · rw [hook_zero hk (by
        by_cases r : y < k
        · exact Or.inl r
        · exact Or.inr (by_contra fun s => q ⟨not_lt.mp r,s⟩)),abs_zero]
      positivity
    obtain ⟨o1,o2⟩ := only y hy ne q.1 q.2
    have my := abs_le.mp (hm B hB hw k y hk hy q.1 q.2)
    have low : c*(E*k)/dst n i ≤ H L n k (dst n i) - H L n k ((y:ℤ)-n) := by
      rcases le_total ((k:ℤ)-1-((y:ℤ)-n)) ((y:ℤ)-n) with r|r
      · have ex : Long.exc n y B := by unfold Long.exc; rw [if_pos (by omega)]; exact hy
        have := lf y o1 ex
        unfold dst at this ⊢
        rw [if_pos (show n ≤ y by omega)] at this
        exact gain L n k E hL hbig _ _ (by unfold dst at h1; omega) (by omega) this
      · have ex : Long.exc n (y-k) B := by unfold Long.exc; rw [if_neg (by omega)]; exact q.2
        have := lf (y-k) o2 ex
        rw [← H_mirror L n k ((y:ℤ)-n)]
        refine gain L n k E hL hbig _ _ h1 (by omega) (le_trans ?_ this)
        unfold dst; rw [if_neg (show ¬ n ≤ y-k by omega)]; omega
    have nz' := (hook_size hk hy q.1 q.2).1
    have l : log |hook B k y| ≤ log (1/(2*(n:ℝ))*|hook B k x|) := by
      rw [log_mul (by positivity) hp.ne',one_div,log_inv]
      rw [← hH] at low
      linarith [mx.1,mx.2,my.1,my.2]
    exact (log_le_log_iff (abs_pos.mpr nz') (by positivity)).mp l
  have rest : |∑ y ∈ B.erase x, hook B k y| ≤ 1/2*|hook B k x| := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (1/(2*n)*|hook B k x|)
      fun y hy => small y (mem_of_mem_erase hy) (ne_of_mem_erase hy)).trans ?_)
    rw [nsmul_eq_mul]
    have : ((B.erase x).card:ℝ) ≤ n := by
      have := (card_le_card (erase_subset x B)).trans_eq (mem_beads.mp hB).1
      exact_mod_cast this
    calc _ ≤ (n:ℝ)*(1/(2*n)*|hook B k x|) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by field_simp; ring
  rw [← add_sum_erase B _ hx,mul_add]
  have s1 := hook_sign hkx hxk
  rw [← sg] at s1
  have sq : sign n k i B * sign n k i B = 1 := by
    rw [sg,← pow_add,← two_mul,pow_mul]; simp
  have sa : |sign n k i B| = 1 := by rw [sg,abs_pow,abs_neg,abs_one,one_pow]
  have t1 : sign n k i B * hook B k x = |hook B k x| := by
    conv_lhs => rw [s1]
    rw [← mul_assoc,sq,one_mul]
  have t2 : |sign n k i B * ∑ y ∈ B.erase x, hook B k y| ≤ 1/2*|hook B k x| := by
    rw [abs_mul,sa,one_mul]; exact rest
  have := (abs_le.mp t2).1
  rw [t1]
  linarith

end SignLaws.Long
