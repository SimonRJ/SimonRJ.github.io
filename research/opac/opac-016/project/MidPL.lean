import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! One-dimensional discrete midpoint inequality on finite integer-valued
measures, proved by a unit-mass quantile coupling and arithmetic–geometric
means. No real logarithms or limits are needed. -/
namespace MidPL
open Finset
set_option maxHeartbeats 900000

theorem pair_bound (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    b^n * ((n+1)*a-n*b) ≤ a^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [pow_succ b n,pow_succ a (n+1)]
    linarith only [mul_le_mul_of_nonneg_right ih ha,
      mul_nonneg (mul_nonneg (show (0:ℚ) ≤ (n:ℚ)+1 by positivity)
        (pow_nonneg hb n)) (sq_nonneg (a-b))]

theorem mean_bound (s : Finset ℕ) (f : ℕ → ℚ) (hf : ∀ i ∈ s, 0 ≤ f i)
    (a : ℚ) (ha : 0 ≤ a) (hs : ∑ i ∈ s, f i ≤ s.card*a) :
    ∏ i ∈ s, f i ≤ a^s.card := by
  induction s using Finset.induction_on generalizing a with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,card_insert_of_not_mem hi]
    rw [sum_insert hi,card_insert_of_not_mem hi,Nat.cast_succ] at hs
    have fi := hf i (mem_insert_self _ _)
    have fs : ∀ j ∈ s, 0 ≤ f j := fun j hj => hf j (mem_insert_of_mem hj)
    by_cases h : s = ∅
    · subst s; simpa using hs
    have sc : (0:ℚ) < s.card := by exact_mod_cast (card_pos.mpr (nonempty_iff_ne_empty.mpr h))
    let b := (∑ j ∈ s, f j)/(s.card : ℚ)
    have hb : 0 ≤ b := div_nonneg (sum_nonneg fs) sc.le
    have beq : s.card*b=∑ j ∈ s, f j := mul_div_cancel₀ _ sc.ne'
    have le := ih fs b hb beq.ge
    calc
      _ ≤ f i * b^s.card := mul_le_mul_of_nonneg_left le fi
      _ ≤ b^s.card * ((s.card+1)*a-s.card*b) := by
        rw [mul_comm (f i)]
        exact mul_le_mul_of_nonneg_left (by linarith only [hs,beq]) (pow_nonneg hb _)
      _ ≤ _ := pair_bound _ _ ha hb _

def K (n : ℕ) : ℚ := (n:ℚ)^n
def step (n : ℕ) : ℚ := K (n+1)/K n

theorem Kpos (n : ℕ) : 0 < K n := by
  cases n with
  | zero => simp [K]
  | succ n => unfold K; positivity

theorem step_pos (n : ℕ) : 0 < step n := div_pos (Kpos _) (Kpos _)

theorem step_mono : Monotone step := by
  apply monotone_nat_of_le_succ
  intro n
  unfold step
  rw [div_le_div_iff₀ (Kpos _) (Kpos _)]
  by_cases z : n=0
  · subst n; norm_num [K]
  have pn : (0:ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero z
  have t := pair_bound ((n:ℚ)*(n+2)) (((n:ℚ)+1)^2) (by positivity) (by positivity) n
  rw [show ((n:ℚ)+1)*(n*(n+2))-n*(n+1)^2=n*(n+1) by ring,
      mul_pow, pow_succ (n:ℚ) n, pow_succ ((n:ℚ)+2) n] at t
  have u := mul_le_mul_of_nonneg_right t (show (0:ℚ) ≤ (n:ℚ)+1 by positivity)
  have v := mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg pn.le n) pn.le)
    (pow_nonneg (show (0:ℚ) ≤ (n:ℚ)+2 by positivity) n))
    (show (0:ℚ) ≤ (n:ℚ)+2 by positivity)
  apply le_of_mul_le_mul_left _ pn
  unfold K
  push_cast
  rw [show (n:ℚ)+1+1=n+2 by ring, pow_succ ((n:ℚ)+1) n,
    pow_succ ((n:ℚ)+2) (n+1),pow_succ ((n:ℚ)+2) n]
  rw [← pow_mul, mul_comm 2 n, pow_mul] at u
  linarith only [u,v]

abbrev Seq := ℕ → ℤ
def count (X : Seq) (n : ℕ) (z : ℤ) := ((range n).filter (fun i => X i = z)).card
def weight (X : Seq) (n : ℕ) := ∏ i ∈ range n, (count X n (X i) : ℚ)

theorem count_pos {X : Seq} {n i : ℕ} (hi : i ∈ range n) :
    0 < count X n (X i) :=
  card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩

theorem group_weight (X : Seq) (n : ℕ) (s : Finset ℤ) (hs : ∀ i ∈ range n, X i ∈ s) :
    weight X n = ∏ j ∈ s, K (count X n j) := by
  unfold weight
  rw [← prod_fiberwise_of_maps_to (g := X) hs]
  apply prod_congr rfl
  intro j _
  calc
    _ = ∏ _i ∈ (range n).filter (fun i => X i = j), (count X n j:ℚ) := by
        apply prod_congr rfl; intro i hi
        rw [(mem_filter.mp hi).2]
    _ = _ := by rw [prod_const]; rfl

/-- When a quantile list is extended by one entry, only its own multiplicity changes in the product of c^c. -/
theorem weight_succ (X : Seq) (n : ℕ) :
    weight X (n+1) = weight X n * step (count X n (X n)) := by
  let s := (range (n+1)).image X
  have hs : ∀ i ∈ range (n+1), X i ∈ s := fun i h => mem_image_of_mem X h
  have ht : ∀ i ∈ range n, X i ∈ s := fun i h =>
    hs i (mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp h)))
  have h₀ := hs n (mem_range.mpr (Nat.lt_succ_self _))
  have hc : count X (n+1) (X n)=count X n (X n)+1 := by
    simp [count,range_add_one,filter_insert]
  rw [group_weight X _ _ hs,group_weight X _ _ ht,
    ← prod_erase_mul s (fun j => K (count X (n+1) j)) h₀,
    ← prod_erase_mul s (fun j => K (count X n j)) h₀, hc, mul_assoc]
  unfold step
  rw [mul_div_cancel₀ _ (Kpos _).ne']
  congr 1
  apply prod_congr rfl
  intro j hj
  have hx := (mem_erase.mp hj).1.symm
  simp [count,range_add_one,filter_insert,hx]

theorem weight_pos (X : Seq) (n : ℕ) : 0 < weight X n := by
  induction n with
  | zero => simp [weight]
  | succ n ih => rw [weight_succ]; exact mul_pos ih (step_pos _)

def lower (X Y : Seq) : Seq := fun i => (X i + Y i)/2
def upper (X Y : Seq) : Seq := fun i => (X i + Y i+1)/2

def Sorted (X : Seq) (n : ℕ) : Prop :=
  ∀ i j, i < j → j < n → X i ≤ X j

theorem count_mono {X Y : Seq} {n : ℕ}
    (h : ∀ i < n, X i = X n → Y i = Y n) :
    count X n (X n) ≤ count Y n (Y n) := by
  apply card_le_card
  intro i hi
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,h i (mem_range.mp hi) he⟩

/-- A tie with the new rounded coordinate requires the same input sum or
a sum one lower. Sorted inputs with that second sum must all be the same pair.
Thus one can pair the output counts with dominating input counts. -/
theorem tie (X Y : Seq) (n : ℕ) (hx : Sorted X (n+1)) (hy : Sorted Y (n+1)) :
    (count (lower X Y) n (lower X Y n) ≤ count X n (X n) ∧
     count (upper X Y) n (upper X Y n) ≤ count Y n (Y n)) ∨
    (count (lower X Y) n (lower X Y n) ≤ count Y n (Y n) ∧
     count (upper X Y) n (upper X Y n) ≤ count X n (X n)) := by
  by_cases h : ∀ i < n, X i + Y i + 1 = X n + Y n → X i = X n
  · by_cases p : (X n+Y n)%2=1
    · left
      constructor <;> apply count_mono <;> intro i hi he <;>
        have hx' := hx i n hi (by omega) <;> have hy' := hy i n hi (by omega) <;>
        have hh := h i hi <;> simp [lower,upper] at he <;> omega
    · right
      constructor <;> apply count_mono <;> intro i hi he <;>
        have hx' := hx i n hi (by omega) <;> have hy' := hy i n hi (by omega) <;>
        have hh := h i hi <;> simp [lower,upper] at he <;> omega
  push_neg at h
  obtain ⟨j,hj,he,hne⟩ := h
  have hjx := hx j n hj (by omega)
  have hjy := hy j n hj (by omega)
  have h' : ∀ i < n, X i + Y i + 1 = X n + Y n → Y i = Y n := by
    intro i hi he'
    have hh := hy i n hi (by omega)
    rcases lt_trichotomy i j with l|e|r
    · have h₀ := hx i j l (by omega); omega
    · subst i; omega
    · have h₀ := hy j i r (by omega); omega
  by_cases p : (X n+Y n)%2=1
  · right
    constructor <;> apply count_mono <;> intro i hi eq <;>
      have hx' := hx i n hi (by omega) <;> have hy' := hy i n hi (by omega) <;>
      have hh := h' i hi <;> simp [lower,upper] at eq <;> omega
  · left
    constructor <;> apply count_mono <;> intro i hi eq <;>
      have hx' := hx i n hi (by omega) <;> have hy' := hy i n hi (by omega) <;>
      have hh := h' i hi <;> simp [lower,upper] at eq <;> omega

theorem weight_le (X Y : Seq) (n : ℕ) (hx : Sorted X n) (hy : Sorted Y n) :
    weight (lower X Y) n * weight (upper X Y) n ≤ weight X n * weight Y n := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    have w := ih (fun i j h l => hx i j h (by omega)) (fun i j h l => hy i j h (by omega))
    rw [weight_succ, weight_succ, weight_succ, weight_succ, mul_mul_mul_comm,
      mul_mul_mul_comm (weight X n)]
    apply mul_le_mul w _ (mul_nonneg (step_pos _).le (step_pos _).le)
      (mul_nonneg (weight_pos _ _).le (weight_pos _ _).le)
    rcases tie X Y n hx hy with ⟨l,r⟩|⟨l,r⟩
    · exact mul_le_mul (step_mono l) (step_mono r) (step_pos _).le (step_pos _).le
    · rw [mul_comm (step (count X n (X n)))]
      exact mul_le_mul (step_mono l) (step_mono r) (step_pos _).le (step_pos _).le

def atIndex (l : List ℤ) : Seq := fun i => l[i]?.getD 0

theorem atIndex_eq {l : List ℤ} {i : ℕ} (hi : i < l.length) : atIndex l i = l[i] := by
  simp [atIndex,List.getElem?_eq_getElem hi]

theorem count_list (l : List ℤ) (z : ℤ) :
    count (atIndex l) l.length z = l.count z := by
  induction l using List.reverseRecOn with
  | nil => simp [count]
  | append_singleton l a ih =>
    have e : count (atIndex (l++[a])) l.length z = count (atIndex l) l.length z := by
      unfold count
      congr 1
      apply filter_congr
      intro i hi
      have h := mem_range.mp hi
      rw [atIndex_eq (by simp;omega),atIndex_eq h,List.getElem_append_left h]
    have f : atIndex (l++[a]) l.length = a := by
      rw [atIndex_eq (by simp),List.getElem_append_right (le_refl _)]
      simp
    rw [List.length_append,List.length_singleton,List.count_append]
    change count _ _ _ = _ + _
    rw [← ih, ← e]
    by_cases h : a=z
    · subst a; simp [count,range_add_one,filter_insert,f]
    · simp [count,range_add_one,filter_insert,f,h]

theorem list_exists (s : Finset ℤ) (f : ℤ → ℕ) :
    ∃ l : List ℤ, l.length = ∑ i ∈ s, f i ∧
       ∀ z : ℤ, l.count z = if z ∈ s then f z else 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[], by simp⟩
  | @insert i s hi ih =>
    obtain ⟨l,hl,hc⟩ := ih
    refine ⟨List.replicate (f i) i ++ l, by simp [hl,sum_insert hi], ?_⟩
    intro z
    rw [List.count_append,List.count_replicate,hc]
    by_cases h : i=z
    · subst i; simp [hi]
    · simp [h,Ne.symm h]

theorem quantile (s : Finset ℤ) (f : ℤ → ℕ) (n : ℕ) (hn : ∑ i ∈ s, f i = n) :
    ∃ X : Seq, Sorted X n ∧ (∀ i ∈ range n, X i ∈ s) ∧
      ∀ z ∈ s, count X n z = f z := by
  obtain ⟨l,hl,hc⟩ := list_exists s f
  let cmp := fun a b : ℤ => decide (a ≤ b)
  let x := l.mergeSort cmp
  have hx : x.Perm l := List.mergeSort_perm _ _
  have len := hx.length_eq.trans (hl.trans hn)
  have so : x.Pairwise (fun a b => cmp a b = true) := by
    apply List.sorted_mergeSort
    · simp [cmp]; intros; omega
    · intro a b; simp [cmp]; omega
  rw [← len]
  refine ⟨atIndex x, ?_,?_,?_⟩
  · intro i j ij hj
    have hi := ij.trans hj
    rw [atIndex_eq hi,atIndex_eq hj]
    simpa [cmp] using List.pairwise_iff_getElem.mp so i j hi hj ij
  · intro i hi
    have hp := count_pos (X:=atIndex x) hi
    rw [count_list, hx.count_eq, hc] at hp
    split at hp
    · assumption
    · omega
  · intro z hz; rw [count_list,hx.count_eq,hc,if_pos hz]

theorem Qprod_le (s : Finset ℕ) (f g : ℕ → ℚ) (hf : ∀ i ∈ s, 0 ≤ f i)
    (h : ∀ i ∈ s, f i ≤ g i) :
    0 ≤ ∏ i ∈ s, f i ∧ ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have a := hf i (mem_insert_self _ _)
    have b := h i (mem_insert_self _ _)
    obtain ⟨c,d⟩ := ih (fun j hj => hf j (mem_insert_of_mem hj))
      (fun j hj => h j (mem_insert_of_mem hj))
    rw [prod_insert hi,prod_insert hi]
    exact ⟨mul_nonneg a c,mul_le_mul b d c (a.trans b)⟩

def evalProd (X : Seq) (n : ℕ) (h : ℤ → ℕ) :=
   ∏ i ∈ range n, (h (X i) : ℚ)

/-- Apply arithmetic–geometric mean to h divided by the output multiplicity.
Each used position contributes exactly h to the sum of these quotients. -/
theorem output_bound (X : Seq) (n : ℕ) (hn : 0<n) (s : Finset ℤ)
    (hs : ∀ i ∈ range n, X i ∈ s) (h : ℤ → ℕ) :
    0 ≤ evalProd X n h ∧ evalProd X n h ≤
      ((∑ z ∈ s, h z : ℕ) / (n : ℚ))^n * weight X n := by
  let f (i : ℕ) : ℚ := h (X i) / (count X n (X i) : ℚ)
  have hf : ∀ i ∈ range n, 0 ≤ f i := by intro i _; exact div_nonneg (by positivity) (by positivity)
  have hsum : ∑ i ∈ range n, f i ≤ (∑ z ∈ s, h z : ℕ) := by
    rw [← sum_fiberwise_of_maps_to (g:=X) hs,Nat.cast_sum]
    apply sum_le_sum
    intro z _
    calc
      _ = ∑ _i ∈ (range n).filter (fun i => X i = z),
          (h z:ℚ)/(count X n z:ℚ) := by
            apply sum_congr rfl
            intro i hi; unfold f; rw [(mem_filter.mp hi).2]
      _ = (count X n z:ℚ)*((h z:ℚ)/(count X n z:ℚ)) := by
            rw [sum_const,nsmul_eq_mul]; rfl
      _ ≤ _ := by
        by_cases c : count X n z = 0
        · simp [c]
        · rw [mul_div_cancel₀ _ (by exact_mod_cast c)]
  let a : ℚ := (∑ z ∈ s, h z : ℕ) / (n:ℚ)
  have avg : ∑ i ∈ range n, f i ≤ ((range n).card:ℚ)*a := by
    unfold a
    rw [card_range,mul_div_cancel₀ _ (by exact_mod_cast hn.ne')]
    exact hsum
  have t := mean_bound (range n) f hf a (div_nonneg (by positivity) (by positivity)) avg
  unfold f at t
  rw [prod_div_distrib,card_range] at t
  refine ⟨(Qprod_le _ (fun i => (h (X i):ℚ)) _ (by intros; positivity)
      (fun _ _ => le_rfl)).1, ?_⟩
  exact (div_le_iff₀ (weight_pos X n)).mp t

theorem input_eq (X : Seq) (n : ℕ) (s : Finset ℤ) (hs : ∀ i ∈ range n, X i ∈ s)
    (f : ℤ → ℕ) (G : ℕ) (hc : ∀ z ∈ s, count X n z = f z * G) :
    weight X n = evalProd X n f * (G:ℚ)^n := by
  unfold weight evalProd
  calc
    _ = ∏ i ∈ range n, (f (X i):ℚ) * (G:ℚ) := by
      apply prod_congr rfl; intro i hi; rw [hc _ (hs i hi),Nat.cast_mul]
    _ = _ := by rw [prod_mul_distrib,prod_const,card_range]

/-- Discrete Prékopa–Leindler inequality for finite supports and natural
weights. S,T contain the two possible midpoint images. -/
theorem discrete (s t S T : Finset ℤ) (f g h k : ℤ → ℕ)
    (hm : ∀ x ∈ s, ∀ y ∈ t, (x+y)/2 ∈ S ∧ (x+y+1)/2 ∈ T)
    (hp : ∀ x ∈ s, ∀ y ∈ t, f x * g y ≤ h ((x+y)/2) * k ((x+y+1)/2)) :
    (∑ i ∈ s, f i) * (∑ j ∈ t, g j) ≤ (∑ z ∈ S, h z) * (∑ z ∈ T, k z) := by
  let F := ∑ i ∈ s, f i
  let G := ∑ j ∈ t, g j
  let H := ∑ z ∈ S, h z
  let K := ∑ z ∈ T, k z
  let n := F*G
  change n ≤ H*K
  by_cases z : n=0
  · exact z ▸ Nat.zero_le _
  have hn : 0<n := Nat.pos_of_ne_zero z
  obtain ⟨X,xs,xm,xc⟩ := quantile s (fun i => f i*G) n (by rw [←sum_mul])
  obtain ⟨Y,ys,ym,yc⟩ := quantile t (fun i => g i*F) n (by rw [←sum_mul]; exact mul_comm G F)
  let U := lower X Y
  let V := upper X Y
  have um : ∀ i ∈ range n, U i ∈ S :=
    fun i hi => (hm _ (xm i hi) _ (ym i hi)).1
  have vm : ∀ i ∈ range n, V i ∈ T :=
    fun i hi => (hm _ (xm i hi) _ (ym i hi)).2
  have cell : evalProd X n f * evalProd Y n g ≤ evalProd U n h * evalProd V n k := by
    unfold evalProd
    rw [← prod_mul_distrib,←prod_mul_distrib]
    apply (Qprod_le _ _ _ _ _).2
    · intros; positivity
    · intro i hi
      exact_mod_cast hp _ (xm i hi) _ (ym i hi)
  have hxy : weight X n*weight Y n ≤
      evalProd U n h * evalProd V n k * (n:ℚ)^n := by
    rw [input_eq X n s xm f G xc, input_eq Y n t ym g F yc,mul_mul_mul_comm,
      ←mul_pow, ←Nat.cast_mul, mul_comm G F]
    exact mul_le_mul_of_nonneg_right cell (by positivity)
  obtain ⟨hu,hup⟩ := output_bound U n hn S um h
  obtain ⟨hv,hvp⟩ := output_bound V n hn T vm k
  have step := mul_le_mul_of_nonneg_right
      (mul_le_mul hup hvp hv (hu.trans hup)) (pow_nonneg (show (0:ℚ) ≤ n by positivity) n)
  have hnQ : (n:ℚ) ≠ 0 := by exact_mod_cast z
  have eq : ((H:ℚ)/n)^n * weight U n * (((K:ℚ)/n)^n * weight V n) * (n:ℚ)^n =
      weight U n * weight V n * (((H:ℚ)*K)/n)^n := by
    rw [mul_mul_mul_comm, mul_comm _ (weight U n * weight V n),mul_assoc,
      ←mul_pow,←mul_pow,mul_assoc ((H:ℚ)/n),div_mul_cancel₀ _ hnQ,div_mul_eq_mul_div]
  change _ ≤ ((H:ℚ)/n)^n * weight U n * (((K:ℚ)/n)^n * weight V n) * (n:ℚ)^n at step
  rw [eq] at step
  have h1 : weight U n * weight V n ≤ weight U n * weight V n * (((H:ℚ)*K)/n)^n :=
    (weight_le X Y n xs ys).trans (hxy.trans step)
  have h2 : (1:ℚ)^n ≤ (((H:ℚ)*K)/n)^n := by
    rw [one_pow]
    apply le_of_mul_le_mul_left _ (mul_pos (weight_pos U n) (weight_pos V n))
    rw [mul_one]
    exact h1
  have h3 := (pow_le_pow_iff_left₀ (by norm_num : (0:ℚ) ≤ 1) (div_nonneg (by positivity) (by positivity)) z).mp h2
  rw [le_div_iff₀ (by positivity),one_mul] at h3
  exact_mod_cast h3

#print axioms discrete
end MidPL

namespace MidPL
open Finset
set_option maxHeartbeats 900000
abbrev Row := List ℤ
/-- Quantities at every point of an integer box, with zero weights allowed. -/
def cube (s : Finset ℤ) : ℕ → Finset Row
  | 0 => {[]}
  | d+1 => (s ×ˢ cube s d).image (fun p => p.1 :: p.2)

theorem cube_sum (s : Finset ℤ) (n : ℕ) (f : Row → ℕ) :
    ∑ x ∈ cube s (n+1), f x = ∑ i ∈ s, ∑ x ∈ cube s n, f (i::x) := by
  rw [cube]
  rw [sum_image, sum_product]
  rintro ⟨a,x⟩ _ ⟨b,y⟩ _ e
  simp at e
  exact Prod.ext e.1 e.2

/-- At every step choose a rounding order from the two preceding prefixes.
The empty prefixes encode the order used for the first coordinate. -/
abbrev Plan := Row → Row → Bool

def extend (d : Plan) (a b : ℤ) : Plan := fun x y => d (a::x) (b::y)

def rounds : Plan → Row → Row → Row × Row
  | d,a::x,b::y =>
    let z := rounds (extend d a b) x y
    if d [] [] then ((a+b+1)/2::z.1,(a+b)/2::z.2)
    else ((a+b)/2::z.1,(a+b+1)/2::z.2)
  | _,_,_ => ([],[])

theorem adaptive (s : Finset ℤ)
    (hs : ∀ x ∈ s, ∀ y ∈ s, (x+y)/2 ∈ s ∧ (x+y+1)/2 ∈ s)
    (n : ℕ) (d : Plan) (f g h k : Row → ℕ)
    (hp : ∀ x ∈ cube s n, ∀ y ∈ cube s n,
      f x*g y ≤ h (rounds d x y).1 * k (rounds d x y).2) :
    (∑ x ∈ cube s n, f x) * (∑ x ∈ cube s n, g x) ≤
    (∑ x ∈ cube s n, h x) * (∑ x ∈ cube s n, k x) := by
  induction n generalizing d f g h k with
  | zero => simpa [cube,rounds] using hp [] (by simp [cube]) [] (by simp [cube])
  | succ n ih =>
    have mem : ∀ a ∈ s, ∀ x ∈ cube s n, a::x ∈ cube s (n+1) := by
      intro a ha x hx
      exact mem_image.mpr ⟨(a,x),mem_product.mpr ⟨ha,hx⟩,rfl⟩
    simp only [cube_sum]
    by_cases d₀ : d [] [] = true
    · rw [mul_comm (∑ i ∈ s, ∑ x ∈ cube s n, h (i::x))]
      apply discrete s s s s _ _ _ _ hs
      intro a ha b hb
      rw [mul_comm (∑ x ∈ cube s n, k ((a+b)/2::x))]
      apply ih (extend d a b)
      intro x hx y hy
      simpa only [rounds,d₀,if_true] using hp (a::x) (mem _ ha x hx) (b::y) (mem _ hb y hy)
    · apply discrete s s s s _ _ _ _ hs
      intro a ha b hb
      apply ih (extend d a b)
      intro x hx y hy
      simpa only [rounds,d₀,if_false] using hp (a::x) (mem _ ha x hx) (b::y) (mem _ hb y hy)

#print axioms adaptive
end MidPL

namespace MidPL
open Finset
set_option maxHeartbeats 900000

/-- The unnormalised mass of a discrete upper tail. The lower-tail
application uses the negative degree. -/
def tail (B : Finset Row) (f : Row → ℕ) (deg : Row → ℤ) (a : ℤ) : ℕ :=
  ∑ x ∈ B, if a ≤ deg x then f x else 0

def excluded (B : Finset Row) (f : Row → ℕ) (good : Row → Bool) : ℕ :=
  ∑ x ∈ B, if good x then 0 else f x

/-- Integer-count tail comparison from the two pointwise conditions.
E measures the largest permitted error in twice the midpoint degree.
Only the first input is restricted by the good-event test. -/
theorem tail_transfer (s : Finset ℤ)
    (hs : ∀ x ∈ s, ∀ y ∈ s, (x+y)/2 ∈ s ∧ (x+y+1)/2 ∈ s)
    (n : ℕ) (d : Plan) (f : Row → ℕ) (deg : Row → ℤ)
    (good : Row → Bool) (a b c E : ℤ) (hE : 2*c+E ≤ a+b)
    (hp : ∀ x ∈ cube s n, ∀ y ∈ cube s n, good x = true → 0 < f x → 0 < f y →
      f x*f y ≤ f (rounds d x y).1 * f (rounds d x y).2 ∧
      deg x+deg y ≤ 2*deg (rounds d x y).1+E ∧
      deg x+deg y ≤ 2*deg (rounds d x y).2+E) :
    tail (cube s n) f deg a * tail (cube s n) f deg b ≤
      tail (cube s n) f deg c ^ 2 +
      excluded (cube s n) f good * tail (cube s n) f deg b := by
  let B := cube s n
  let q := fun x => if a ≤ deg x ∧ good x = true then f x else 0
  let u := fun x => if b ≤ deg x then f x else 0
  let v := fun x => if c ≤ deg x then f x else 0
  have hA : tail B f deg a ≤ (∑ x ∈ B, q x) + excluded B f good := by
    unfold tail excluded
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro x _
    unfold q
    by_cases z : good x = true <;> simp [z]
    split_ifs <;> omega
  have cmp : (∑ x ∈ B, q x) * tail B f deg b ≤ tail B f deg c ^ 2 := by
    rw [sq]
    apply adaptive s hs n d q u v v
    intro x hx y hy
    unfold q u v
    by_cases x1 : a ≤ deg x ∧ good x = true
    · by_cases y1 : b ≤ deg y
      · by_cases xn : 0 < f x
        · by_cases yn : 0 < f y
          · obtain ⟨m,p,r⟩ := hp x hx y hy x1.2 xn yn
            have l : c ≤ deg (rounds d x y).1 := by omega
            have k : c ≤ deg (rounds d x y).2 := by omega
            simpa only [if_pos x1,if_pos y1,if_pos l,if_pos k] using m
          · simp [Nat.eq_zero_of_not_pos yn]
        · simp [Nat.eq_zero_of_not_pos xn]
      · simp [y1]
    · simp [x1]
  have h := Nat.mul_le_mul_right (tail B f deg b) hA
  rw [add_mul] at h
  exact h.trans (Nat.add_le_add_right cmp _)

#print axioms tail_transfer
end MidPL
