import SignLaws.LongScale

/-!
# One hook dominates also for long cycles

For almost all partitions with a hook of length `k`, one of these hooks lies clearly further from
the middle than all others. Hence the sum over the hooks is not zero.
-/
noncomputable section
open Finset Real Filter Topology
open scoped Classical Nat
namespace SignLaws.Long
open OPAC038 OPAC038.Singletons OPAC038.Tilt.ExactDegree
open OPAC038.Limit (positive_p)

/-- The gain between two hooks at the distance `2E`, also across the middle. -/
theorem H_gain_two : ∃ c : ℝ, 0 < c ∧ ∀ L M k E : ℕ, 0 < L → 2*L < M → ∀ A b : ℤ,
    4*L+1 ≤ k → E ≤ k → (k:ℤ) ≤ 2*b+2 → b+2*E ≤ A → c*(E*E)/A ≤ H L M k A - H L M k b := by
  obtain ⟨c,hc,g⟩ := G_gain
  refine ⟨c,hc,fun L M k E hL hM A b hk hE h2 h3 => ?_⟩
  have M0 : 0 < M := by omega
  have m := H_mono (L:=L) hL M0 k h2 (show b ≤ A-E by omega)
  have A0 : (0:ℝ) < A := by exact_mod_cast (show 0 < A by omega)
  have G2 : ∀ (i : ℕ) (u : ℤ), 2*(L:ℤ) ≤ u → u+i ≤ A → c*i/A ≤ G L M (u+i) - G L M u := by
    intro i
    induction i with
    | zero => intro u _ _; simp
    | succ i ih =>
      intro u hu hA
      push_cast at hA ⊢
      have a := ih u hu (by omega)
      have b := g L M hL hM (u+i) (by omega)
      have u0 : (0:ℝ) < ((u+i:ℤ):ℝ) := by exact_mod_cast (show 0 < u+i by omega)
      have : c/A ≤ c/((u+i:ℤ):ℝ) :=
        div_le_div_of_nonneg_left hc.le u0 (by exact_mod_cast (show u+i ≤ A by omega))
      rw [← add_assoc]
      have e : c*((i:ℝ)+1)/A = c*i/A+c/A := by ring
      rw [e]; linarith
  have G3 : ∀ e : ℕ, e ≤ E → c*(e*E)/A ≤ H L M k (A-E+e) - H L M k (A-E) := by
    intro e
    induction e with
    | zero => intro _; simp
    | succ e ih =>
      intro he
      have a := ih (by omega)
      have s := H_step L M k (A-E+e)
      have b := G2 E (A-E+e+1-E) (by omega) (by omega)
      rw [show A-E+e+1-(E:ℤ)+E = A-E+e+1 by ring] at b
      have d : G L M (A-E+e+1-k) ≤ G L M (A-E+e+1-E) := by
        rcases le_total 0 (A-E+e+1-(k:ℤ)) with x|x
        · exact G_le hL M0 x (by omega)
        · rw [← G_even]; exact G_le hL M0 (by omega) (by omega)
      push_cast
      rw [show A-(E:ℤ)+((e:ℤ)+1) = A-E+e+1 by ring]
      have e : c*(((e:ℝ)+1)*E)/A = c*(e*E)/A+c*E/A := by ring
      rw [e]; linarith
  have := G3 E le_rfl
  rw [sub_add_cancel] at this
  linarith

/-- The distance of the further end of a hook. -/
def far (n k x : ℕ) : ℤ := max ((x:ℤ)-n) (k-1-((x:ℤ)-n))

theorem far_H (L n k x : ℕ) : H L n k ((x:ℤ)-n) = H L n k (far n k x) := by
  unfold far
  rcases max_choice ((x:ℤ)-n) (k-1-((x:ℤ)-n)) with h|h
  · rw [h]
  · rw [h,H_mirror]

theorem far_hi {n k x : ℕ} {B : Finset ℕ} (hB : B ∈ beads n n) (ho : ¬ outer n B) (hi0 : 0 < hi n)
    (hx : x ∈ rem k B) : far n k x < hi n := by
  obtain ⟨h1,h2,h3⟩ := mem_filter.mp hx
  have xr := mem_range.mp (beads_sub hB h1)
  unfold outer at ho
  push_neg at ho
  apply max_lt
  · by_cases t : n ≤ x
    · have := ho x xr (by unfold exc; rwa [if_pos t])
      unfold dst at this; rwa [if_pos t] at this
    · omega
  · by_cases t : n ≤ x-k
    · omega
    · have := ho (x-k) (by omega) (by unfold exc; rwa [if_neg t])
      unfold dst at this; rw [if_neg t] at this
      omega

theorem one_dominates : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ B ∈ beads n n, ¬ wild n B →
    ¬ outer n B → ∀ k E x : ℕ, 4*lengthScale n+1 ≤ k → E ≤ k →
      4*(n:ℝ)^(3/8:ℝ) + 2 + log (2*n) ≤ c*(E*E)/hi n → x ∈ rem k B →
      (∀ y ∈ rem k B, y ≠ x → far n k y + 2*E ≤ far n k x) → total k B ≠ 0 := by
  obtain ⟨c,hc,gain⟩ := H_gain_two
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
  filter_upwards [hook_mean,big,scale_facts 0,log_sc.eventually_ge_atTop 1,
    rate_zero.eventually_le_const one_pos,eventually_gt_atTop 0]
    with n hm hbig hs hl hr hn B hB hw ho k E x hk hE h2 hx hsep
  have hL := length_positive hn
  have hi0 : 0 < hi n := by
    unfold hi
    have r := rate_pos hn
    have : 0 ≤ ⌊3*log (sc n)/rate n - 1/2⌋ := by
      rw [Int.floor_nonneg,sub_nonneg,le_div_iff₀ r]; linarith
    omega
  set L := lengthScale n
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have k0 : 0 < k := by omega
  obtain ⟨xB,hkx,hxk⟩ := mem_filter.mp hx
  have nz := (hook_size k0 xB hkx hxk).1
  have hp : 0 < |hook B k x| := abs_pos.mpr nz
  have mx := abs_le.mp (hm B hB hw k x k0 xB hkx hxk)
  have small (y : ℕ) (hy : y ∈ B) (ne : y ≠ x) : |hook B k y| ≤ 1/(2*n)*|hook B k x| := by
    by_cases q : k ≤ y ∧ y-k ∉ B
    swap
    · rw [hook_zero k0 (by
        by_cases r : y < k
        · exact Or.inl r
        · exact Or.inr (by_contra fun s => q ⟨not_lt.mp r,s⟩)),abs_zero]
      positivity
    have hy' : y ∈ rem k B := mem_filter.mpr ⟨hy,q⟩
    have my := abs_le.mp (hm B hB hw k y k0 hy q.1 q.2)
    have fy : (k:ℤ) ≤ 2*far n k y+2 := by
      have a := le_max_left ((y:ℤ)-n) (k-1-((y:ℤ)-n))
      have b := le_max_right ((y:ℤ)-n) (k-1-((y:ℤ)-n))
      unfold far; omega
    have fx : 0 < far n k x := by
      have a := le_max_left ((x:ℤ)-n) (k-1-((x:ℤ)-n))
      have b := le_max_right ((x:ℤ)-n) (k-1-((x:ℤ)-n))
      unfold far; omega
    have low := gain L n k E hL hbig (far n k x) (far n k y) hk hE fy (hsep y hy' ne)
    rw [← far_H,← far_H] at low
    have low2 : c*(E*E)/hi n ≤ c*(E*E)/far n k x :=
      div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast fx)
        (by exact_mod_cast (far_hi hB ho hi0 hx).le)
    have nz' := (hook_size k0 hy q.1 q.2).1
    have l : log |hook B k y| ≤ log (1/(2*(n:ℝ))*|hook B k x|) := by
      rw [log_mul (by positivity) hp.ne',one_div,log_inv]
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
  intro z
  unfold total at z
  rw [← add_sum_erase B _ xB] at z
  rw [show ∑ y ∈ B.erase x, hook B k y = -hook B k x by linarith,abs_neg] at rest
  linarith

/-- Few partitions have given hooks. -/
theorem fix_count {n k : ℕ} (hk : 0 < k) (J : Finset ℕ) :
    ((beads n n).filter fun B => J ⊆ rem k B).card ≤ p (n-J.card*k) := by
  rw [← beads_count (Nat.sub_le n (J.card*k))]
  refine card_le_card_of_injOn (fun B => moveDn k B J) ?_ ?_
  · intro B hB
    obtain ⟨hB,hJ⟩ := mem_filter.mp hB
    obtain ⟨a,b⟩ := dn_sum hJ
    obtain ⟨c,d⟩ := mem_beads.mp hB
    refine mem_beads.mpr ⟨a.trans c,?_⟩
    have := stair_le (moveDn k B J)
    rw [a,c] at this
    rw [d,Nat.mul_comm] at b
    beta_reduce; omega
  · intro B hB C hC e
    have h1 := (dn_facts hk (mem_filter.mp hB).2).2.1
    have h2 := (dn_facts hk (mem_filter.mp hC).2).2.1
    dsimp only at e
    rw [← h1,← h2,e]

/-- The pairs of hooks at almost the same distance. -/
def pairs (n k E : ℕ) : Finset (ℕ × ℕ) := (range (2*n) ×ˢ range (2*n)).filter fun u =>
  u.1 ≠ u.2 ∧ far n k u.1 < hi n ∧ far n k u.2 < far n k u.1 + 2*E ∧
    far n k u.1 < far n k u.2 + 2*E

theorem pairs_card {n k E h : ℕ} (hh : hi n ≤ h) : (pairs n k E).card ≤ 2*h*(4*E*2) := by
  have sub : pairs n k E ⊆ (Ioo ((k:ℤ)-1-h) h ×ˢ (Ioo (-(2*E:ℤ)) (2*E) ×ˢ (univ : Finset Bool))).image
      fun t => ((t.1+(n:ℤ)).toNat, ((if t.2.2 then max t.1 ((k:ℤ)-1-t.1) + t.2.1 else
        (k:ℤ)-1-(max t.1 (k-1-t.1) + t.2.1)) + (n:ℤ)).toNat) := by
    rintro ⟨x,y⟩ hu
    obtain ⟨-,-,h1,h2,h3⟩ := mem_filter.mp hu
    dsimp only at h1 h2 h3
    rw [mem_image]
    have a1 := le_max_left ((x:ℤ)-n) (k-1-((x:ℤ)-n))
    have a2 := le_max_right ((x:ℤ)-n) (k-1-((x:ℤ)-n))
    have rx : far n k x = max ((x:ℤ)-n) (k-1-((x:ℤ)-n)) := rfl
    rw [← rx] at a1 a2
    have ry : far n k y = (y:ℤ)-n ∨ far n k y = k-1-((y:ℤ)-n) := max_choice _ _
    rcases ry with r|r
    · refine ⟨((x:ℤ)-n,far n k y - far n k x,true),?_,?_⟩
      · simp only [mem_product,mem_Ioo,mem_univ,and_true]
        omega
      · simp only [if_true]
        rw [← rx,r]
        refine Prod.ext ?_ ?_
        · dsimp only; rw [sub_add_cancel]; exact Int.toNat_natCast _
        · dsimp only
          rw [show far n k x + ((y:ℤ)-n - far n k x) + (n:ℤ) = (y:ℤ) by ring]
          exact Int.toNat_natCast _
    · refine ⟨((x:ℤ)-n,far n k y - far n k x,false),?_,?_⟩
      · simp only [mem_product,mem_Ioo,mem_univ,and_true]
        omega
      · simp only [Bool.false_eq_true,if_false]
        rw [← rx,r]
        refine Prod.ext ?_ ?_
        · dsimp only; rw [sub_add_cancel]; exact Int.toNat_natCast _
        · dsimp only
          rw [show (k:ℤ)-1-(far n k x + ((k:ℤ)-1-((y:ℤ)-n) - far n k x)) + (n:ℤ) = (y:ℤ) by ring]
          exact Int.toNat_natCast _
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  rw [card_product,card_product,Int.card_Ioo,Int.card_Ioo,card_univ,Fintype.card_bool]
  apply Nat.mul_le_mul
  · omega
  · apply Nat.mul_le_mul_right; omega

/-- The bead sets with a hook of length `k` and the sum zero. -/
theorem zeros_split {n k E : ℕ} (hk : 0 < k) (hi0 : 0 < hi n) (h : ℕ) (hh : hi n ≤ h)
    (dom : ∀ B ∈ beads n n, ¬ wild n B → ¬ outer n B → ∀ x ∈ rem k B,
      (∀ y ∈ rem k B, y ≠ x → far n k y + 2*E ≤ far n k x) → total k B ≠ 0) :
    ((beads n n).filter fun B => total k B = 0 ∧ (rem k B).card ≠ 0).card ≤
      ((beads n n).filter (wild n)).card + ((beads n n).filter (outer n)).card +
        2*h*(4*E*2)*p (n-2*k) := by
  have sub : ((beads n n).filter fun B => total k B = 0 ∧ (rem k B).card ≠ 0) ⊆
      (beads n n).filter (wild n) ∪ (beads n n).filter (outer n) ∪
        (pairs n k E).biUnion fun u => (beads n n).filter fun B => {u.1,u.2} ⊆ rem k B := by
    intro B hB
    obtain ⟨hB,hz,hr⟩ := mem_filter.mp hB
    rw [mem_union,mem_union]
    by_cases w : wild n B
    · exact Or.inl (Or.inl (mem_filter.mpr ⟨hB,w⟩))
    by_cases o : outer n B
    · exact Or.inl (Or.inr (mem_filter.mpr ⟨hB,o⟩))
    right
    obtain ⟨x,hx,mx⟩ := exists_max_image (rem k B) (far n k) (card_ne_zero.mp hr)
    have : ¬ ∀ y ∈ rem k B, y ≠ x → far n k y + 2*E ≤ far n k x :=
      fun s => dom B hB w o x hx s hz
    push_neg at this
    obtain ⟨y,hy,ne,lt⟩ := this
    have rg (z : ℕ) (hz : z ∈ rem k B) : z ∈ range (2*n) := beads_sub hB (mem_filter.mp hz).1
    rw [mem_biUnion]
    refine ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨rg x hx,rg y hy⟩,ne.symm,
      far_hi hB o hi0 hx,?_,lt⟩,mem_filter.mpr ⟨hB,?_⟩⟩
    · have := mx y hy
      have : far n k x < far n k y + 2*E := lt
      dsimp only; omega
    · intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · exact hx
      · rw [mem_singleton.mp hz]; exact hy
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) ?_))
  refine (card_biUnion_le_card_mul _ _ (p (n-2*k)) fun u hu => ?_).trans
    (Nat.mul_le_mul_right _ (pairs_card hh))
  have := fix_count (n:=n) hk {u.1,u.2}
  rwa [card_pair (mem_filter.mp hu).2.1] at this

end SignLaws.Long
