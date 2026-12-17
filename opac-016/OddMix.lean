import Addition
import OddFormula

/-!
Expanding a hook operator from the one-layer formula.  The coefficient interval
of a nonnegative symmetric unimodal row is derived from its first differences.
-/
namespace OddLayers
open Finset
set_option maxHeartbeats 1000000

def mix (c : ℕ) (u v : ZRow) : ZRow :=
  fun j => ∑ x ∈ range (c+1), u x * v (j-x)

def stepAt (u : ZRow) (a : ℕ) : ℤ := u a-u (a-1:ℤ)

theorem stepSum (u : ZRow) (h : u (-1) = 0) (n : ℕ) :
    (∑ a ∈ range (n+1), stepAt u a) = u n := by
  induction n with
  | zero => simp [stepAt,h]
  | succ n ih =>
    rw [sum_range_succ,ih]
    unfold stepAt
    rw [Nat.cast_succ,show (n:ℤ)+1-1=n by omega]
    omega

theorem Centered.expand {c : ℕ} {u : ZRow} (h : Centered c u) (low : u (-1) = 0)
    (x : ℕ) (hx : x ≤ c) :
    u x = ∑ a ∈ range (c/2+1), if a ≤ x ∧ x ≤ c-a then stepAt u a else 0 := by
  rw [←sum_filter]
  have eq : (range (c/2+1)).filter (fun a => a≤x ∧ x≤c-a) = range (min x (c-x)+1) := by
    ext a
    simp only [mem_filter,mem_range]
    omega
  rw [eq,stepSum u low]
  by_cases b : x ≤ c-x
  · rw [min_eq_left b]
  rw [min_eq_right (by omega),Nat.cast_sub hx,h.sym]

theorem splitBlock (c a : ℕ) (ha : 2*a ≤ c) (v : ZRow) (j : ℤ) :
    (∑ x ∈ range (c+1), if a ≤ x ∧ x ≤ c-a then v (j-x) else 0) =
    block a (c-2*a) v j := by
  rw [←sum_filter]
  unfold block
  symm
  apply sum_bij (fun t _ => a+t)
  · intro t ht
    simp only [mem_range,mem_filter] at ht ⊢
    omega
  · intro t _ r _ h;omega
  · intro x hx
    simp only [mem_range,mem_filter] at hx
    exact ⟨x-a,mem_range.mpr (by omega),by omega⟩
  · intro t _
    rw [Nat.cast_add]
    congr 1
    omega

theorem Centered.superpose {c : ℕ} {u : ZRow} (h : Centered c u) (low : u (-1) = 0)
    (v : ZRow) (j : ℤ) :
    mix c u v j =
      ∑ a ∈ range (c/2+1), stepAt u a * block a (c-2*a) v j := by
  have eq : mix c u v j = ∑ x ∈ range (c+1),
      ∑ a ∈ range (c/2+1), stepAt u a * (if a≤x ∧ x≤c-a then v (j-x) else 0) := by
    apply sum_congr rfl
    intro x hx
    rw [h.expand low x (by have := mem_range.mp hx;omega),sum_mul]
    apply sum_congr rfl
    intro a _
    split <;>simp
  rw [eq,sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [←mul_sum,splitBlock c a (by have := mem_range.mp ha;omega)]

theorem Family.scale {k s q b : ℕ} {v : ZRow} (h : Family k s q b v)
    (m : ℤ) (hm : 0 ≤ m) : Family k s q b (fun j => m * v j) := by
  have t := finiteFamily k s q b m.toNat (fun _ => v) (fun _ _ => h)
  simpa only [sum_const,card_range,nsmul_eq_mul,Int.toNat_of_nonneg hm] using t

theorem Family.mix {k s q t b d : ℕ} {p : ℕ → ℤ} {c : ℕ → ℤ}
    {v u : ZRow} {n : ℕ} (h : Family k s q 0 v)
    (layer : Layer k p c b) (ht : 0<t) (hd : d≤1)
    (center : (n:ℤ) = c t - d) (shape : Centered n u) (low : u (-1) = 0) :
    Family k (s+t) (q+d) b (OddLayers.mix n u v) := by
  have eq := funext (shape.superpose low v)
  rw [eq]
  refine finiteFamily _ _ _ _ _ (fun a j => stepAt u a * block a (n-2*a) v j) ?_
  intro a ha
  apply Family.scale (h.multiply layer ht hd (by omega))
  unfold stepAt
  apply sub_nonneg.mpr
  have z := shape.rises ((a:ℤ)-1) (by omega)
  rwa [show (a:ℤ)-1+1=a by omega] at z

theorem Centered.mixAtom {c : ℕ} {u : ZRow} (h : Centered c u)
    (low : ∀ j, j < 0 → u j = 0) : mix c u atom = u := by
  funext j
  by_cases hj : 0 ≤ j ∧ j ≤ c
  · unfold mix
    rw [sum_eq_single_of_mem j.toNat (mem_range.mpr (by omega))]
    · simp [atom,Int.toNat_of_nonneg hj.1]
    intro t _ ne
    rw [atom,if_neg (by omega),mul_zero]
  have q : u j = 0 := by
    by_cases neg : j<0
    · exact low _ neg
    rw [←h.sym j]
    exact low _ (by omega)
  rw [q]
  unfold mix
  apply sum_eq_zero
  intro t ht
  have := mem_range.mp ht
  rw [atom,if_neg (by omega),mul_zero]

#print axioms Centered.superpose
#print axioms Family.mix
#print axioms Centered.mixAtom
end OddLayers

namespace OddLayers
open Finset
set_option maxHeartbeats 1000000

abbrev HookOp := (ℕ → ℤ) → ℕ → ZRow

/-- Adding one interval to a hook polynomial. The last sum uses positive
occupancies on both parts. Its first factor is the raw layer row (1+x)H. -/
structure HookRules (k : ℕ) (H : HookOp) : Prop where
  empty : ∀ s, 0<s → H (fun _ => 0) s = fun _ => 0
  layerShape : ∀ {p c b}, Layer k p c b → ∀ t, 0<t →
    Centered (c t - 1) (H p t) ∧ (∀ j, j<0 → H p t j = 0)
  addition : ∀ {p c b}, Layer k p c b → ∀ a, Bag k a → ∀ s,
    H (fun j => a j+p j) (s+1) = fun j =>
      H a (s+1) j + H p (s+1) j +
        ∑ z ∈ range s, mix (c (z+1)).toNat (block 0 1 (H p (z+1))) (H a (s-z)) j

variable {k : ℕ} {H : HookOp} {p : ℕ → ℤ} {c : ℕ → ℤ} {b : ℕ}

theorem Layer.centerPositive (layer : Layer k p c b) (t : ℕ) (ht : 0<t) : 1 ≤ c t := by
  cases layer with
  | @interval i j ok =>
    change 1 ≤ ((i:ℤ)+j+1)*t
    have u := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ t by omega)
      (show (0:ℤ) ≤ (i:ℤ)+j+1 by omega)
    linarith only [u,Int.ofNat_nonneg i,Int.ofNat_nonneg j]
  | @point i ok =>
    change 1 ≤ 2*(evenDeg i:ℤ)*t+(2*(i:ℤ)+1-2*(evenDeg i:ℤ))
    have u := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ t by omega)
      (show (0:ℤ) ≤ 2*(evenDeg i:ℤ) by omega)
    linarith only [u,Int.ofNat_nonneg i]

theorem HookRules.single (rules : HookRules k H) (layer : Layer k p c b)
    (t : ℕ) (ht : 0<t) : Family k t 1 b (H p t) := by
  obtain ⟨shape,low⟩ := rules.layerShape layer t ht
  have p0 := layer.centerPositive t ht
  have e : ((c t-1).toNat:ℤ) = c t-1 := by omega
  rw [←e] at shape
  have q := (atomFamily k).mix layer ht (le_refl 1) (by rw [e];simp : ((c t-1).toNat:ℤ)=c t-↑(1:ℕ))
    shape (low (-1) (by omega))
  rw [shape.mixAtom low] at q
  simpa only [zero_add] using q

theorem HookRules.attach (rules : HookRules k H) (layer : Layer k p c b)
    {a : ℕ → ℤ} (bag : Bag k a)
    (ih : ∀ t, 0<t → Family k t 1 0 (H a t))
    (s : ℕ) (hs : 0<s) : Family k s 1 b (H (fun j => a j+p j) s) := by
  cases s with
  | zero => omega
  | succ s =>
    rw [rules.addition layer a bag s]
    refine Family.add (Family.add ((ih (s+1) hs).weaken (Nat.zero_le b))
      (rules.single layer (s+1) hs)) ?_
    refine finiteFamily _ _ _ _ s (fun z =>
      mix (c (z+1)).toNat (block 0 1 (H p (z+1))) (H a (s-z))) ?_
    intro z hz
    obtain ⟨shape,low⟩ := rules.layerShape layer (z+1) (by omega)
    have p0 := layer.centerPositive (z+1) (by omega)
    have e : ((c (z+1)).toNat:ℤ) = c (z+1) - ↑(0:ℕ) := by omega
    have raw := shape.blockCentered 0 1
    rw [show c (z+1)-1+2*0+↑(1:ℕ) = ((c (z+1)).toNat:ℤ) by omega] at raw
    have l : block 0 1 (H p (z+1)) (-1) = 0 := by
      unfold block
      apply sum_eq_zero
      intro x _
      apply low
      omega
    have h := (ih (s-z) (by omega)).mix layer (t:=z+1) (by omega)
      (by omega : 0≤1) e raw l
    rwa [show s-z+(z+1)=s+1 by omega] at h

theorem HookRules.bagFamily (rules : HookRules k H) {a : ℕ → ℤ} (bag : Bag k a) :
    ∀ s, 0<s → Family k s 1 0 (H a s) := by
  induction bag with
  | empty =>
    intro s hs
    rw [rules.empty s hs]
    exact zeroFamily _ _ _ _
  | put old ok ih => exact rules.attach (Layer.interval ok) old ih

theorem HookRules.expansion (rules : HookRules k H) {r : ℕ} {D : Finset ℕ}
    {sign : ℕ → ℤ} (data : OddEstimate.Data r D sign) (hr : r=2*k+1) (hk : 8≤k)
    (a : ℕ → ℤ) (start : a 0 = 0) (outside : ∀ j, 2*k < j → a j = 0)
    (raw : ∀ j < r, (r:ℤ)*(a (j+1)+a j) = OddEstimate.signed r D sign (j+1))
    (s : ℕ) (hs : 0<s) : Expanded k s (fun i => H a s i) := by
  rcases data.layers k hr hk a start outside raw with bag|⟨v,l,bag,ok,rfl⟩
  · exact ((rules.bagFamily bag s hs).weaken (by omega : 0 ≤ 1)).expanded
  exact (rules.attach (Layer.point ok) bag (rules.bagFamily bag) s hs).expanded

theorem HookRules.oddTurn (rules : HookRules k H) {r : ℕ} {D : Finset ℕ}
    {sign : ℕ → ℤ} (data : OddEstimate.Data r D sign) (hr : r=2*k+1) (hk : 8≤k)
    (a : ℕ → ℤ) (start : a 0 = 0) (outside : ∀ j, 2*k < j → a j = 0)
    (raw : ∀ j < r, (r:ℤ)*(a (j+1)+a j) = OddEstimate.signed r D sign (j+1))
    (s : ℕ) (hs : 0<s)
    (central : ∀ i : ℕ, r*s ≤ 2*i+s → 2*i ≤ r*s+s →
      H a s (↑(i-1 : ℕ))*H a s (↑(i+1 : ℕ)) < H a s i*H a s i) :
    Band.Unimodal (fun i => H a s i) := by
  apply expandedTurn k s _ (rules.expansion data hr hk a start outside raw s hs)
  rwa [hr] at central

#print axioms HookRules.single
#print axioms HookRules.attach
#print axioms HookRules.bagFamily
#print axioms HookRules.expansion
#print axioms HookRules.oddTurn
end OddLayers
