import Itinerary

/-!
Signed lexicographic order by finite prefixes. Selected first bits come first
and reverse the remaining order. Prefix length never needs to be chosen
uniformly until an arbitrary finite list of streams is sorted.
-/
namespace Valley
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {n : ℕ}

def key : ℕ → Stream → ℕ
  | 0, _ => 0
  | t+1, w =>
    if w 0 then 2^t-1-key t (Shift 1 w)
    else 2^t + key t (Shift 1 w)

theorem key_next (w : Stream) (t : ℕ) :
    key (t+1) w = if w 0 then 2^t-1-key t (Shift 1 w) else 2^t+key t (Shift 1 w) := by rw [key]

theorem key_lt (w : Stream) (t : ℕ) : key t w < 2^t := by
  induction t generalizing w with
  | zero => simp [key]
  | succ t ih =>
    have := ih (Shift 1 w)
    rw [key,pow_succ]
    split <;> omega

theorem key_head (w : Stream) (t : ℕ) : key (t+1) w < 2^t ↔ w 0 := by
  have := key_lt w t
  rw [key]
  split
  · exact iff_of_true (by omega) ‹_›
  exact iff_of_false (by omega) ‹_›

theorem key_equal {w v : Stream} (t : ℕ) (e : key (t+1) w = key (t+1) v) :
    (w 0 ↔ v 0) ∧ key t (Shift 1 w)=key t (Shift 1 v) := by
  have h : w 0 ↔ v 0 := by rw [←key_head w t,e,key_head]
  refine ⟨h,?_⟩
  have a := key_lt (Shift 1 w) t
  have b := key_lt (Shift 1 v) t
  rw [key,key,h] at e
  split at e <;> omega

theorem key_at {w v : Stream} (j : ℕ) (e : key (j+1) w = key (j+1) v) :
    w j ↔ v j := by
  induction j generalizing w v with
  | zero => exact (key_equal 0 e).1
  | succ j ih =>
    have := ih (key_equal _ e).2
    simpa only [Shift,add_comm 1 j] using this

theorem key_injective {w v : Stream} (h : ∀ t, key t w=key t v) : w=v := by
  funext j
  exact propext (key_at j (h _))

theorem key_refine (w v : Stream) (t : ℕ)
    (h : key t w < key t v) : key (t+1) w < key (t+1) v := by
  induction t generalizing w v with
  | zero => simp [key] at h
  | succ t ih =>
    have a := key_lt (Shift 1 w) t
    have b := key_lt (Shift 1 v) t
    have c := key_lt (Shift 1 w) (t+1)
    have d := key_lt (Shift 1 v) (t+1)
    rw [key_next w,key_next v] at h ⊢
    by_cases x : w 0 <;> by_cases y : v 0 <;> simp only [x,y,if_true,if_false] at h ⊢
    · have u := ih (Shift 1 v) (Shift 1 w) (by omega)
      omega
    · omega
    · omega
    have u := ih (Shift 1 w) (Shift 1 v) (by omega)
    omega

theorem refined (w v : Stream) (t T : ℕ) (h : key t w < key t v)
    (bound : t≤T) : key T w < key T v := by
  induction T,bound using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact key_refine _ _ _ ih

def Sorted (w : Fin (n+1) → Stream) : Prop :=
  ∀ t, Monotone (fun i => key t (w i))

def Closed (w : Fin (n+1) → Stream) : Prop :=
  ∃ τ : Perm n, ∀ i, w (τ i) = Shift 1 (w i)

theorem tape_closed (S : Finset (Fin (n+1))) : Closed (tape S) :=
  ⟨encode S,fun i => tape_shift S i 1⟩

theorem tape_sorted (S : Finset (Fin (n+1))) : Sorted (tape S) := by
  intro t
  induction t with
  | zero => exact fun _ _ _ => le_rfl
  | succ t ih =>
    intro x y h
    rcases h.eq_or_lt with e|l
    · subst y; exact le_rfl
    change key (t+1) (tape S x) ≤ key (t+1) (tape S y)
    rw [key,key,←tape_shift,←tape_shift]
    simp only [Function.iterate_one]
    have a := key_lt (tape S (encode S x)) t
    have b := key_lt (tape S (encode S y)) t
    rcases order_encode S x y l with ⟨q,p⟩|⟨q,p⟩
    · have z : key t (tape S (encode S y)) ≤ key t (tape S (encode S x)) := ih q.le
      rw [if_pos (show tape S x 0 from p)]
      split <;> omega
    have z : key t (tape S (encode S x)) ≤ key t (tape S (encode S y)) := ih q.le
    rw [if_neg (show ¬tape S y 0 from p)]
    split <;> omega

/-- On a finite chain, sorting the same multiset twice gives the same vector. -/
theorem ordered_unique (u v : Fin (n+1) → ℕ) (hu : Monotone u) (hv : Monotone v)
    (σ : Perm n) (h : ∀ i, u i = v (σ i)) : u=v := by
  have le : ∀ a b : Fin (n+1) → ℕ, Monotone a → Monotone b →
      ∀ τ : Perm n, (∀ i, a i=b (τ i)) → ∀ j, a j ≤ b j := by
    intro a b ma mb τ eq j
    by_contra! bad
    have p : ∀ i, i≤j → τ.symm i<j := by
      intro i hi
      by_contra! g
      have z := ma g
      rw [eq (τ.symm i),τ.apply_symm_apply] at z
      exact (not_le_of_gt bad) (z.trans (mb hi))
    let s := (univ : Finset (Fin (n+1))).filter (fun i => i≤j)
    let t := (univ : Finset (Fin (n+1))).filter (fun i => i<j)
    have sub : t ⊆ s := by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.le⟩
    have strict : t ⊂ s := (ssubset_iff_of_subset sub).mpr
      ⟨j,mem_filter.mpr ⟨mem_univ _,le_rfl⟩,by simp [t]⟩
    have small : s.card ≤ t.card := card_le_card_of_injOn τ.symm
      (fun i hi => mem_filter.mpr ⟨mem_univ _,p i (mem_filter.mp hi).2⟩)
      τ.symm.injective.injOn
    exact (not_le_of_gt (card_lt_card strict)) small
  funext i
  exact le_antisymm (le u v hu hv σ h i)
    (le v u hv hu σ.symm (by intro j;rw [h,σ.apply_symm_apply]) i)

theorem sorted_unique {w v : Fin (n+1) → Stream} (hw : Sorted w) (hv : Sorted v)
    (σ : Perm n) (h : ∀ i, w i = v (σ i)) : w=v := by
  funext i
  apply key_injective
  intro t
  have e := ordered_unique _ _ (hw t) (hv t) σ (fun j => congrArg (key t) (h j))
  exact congrFun e i

theorem mask_mem (S : Finset (Fin (n+1))) (x : Fin (n+1)) (q : ℕ)
    (hp : 0<q) (ret : (encode S)^[q] x=x) :
    x∈S ↔ tape S x (q-1) := by
  rw [tape,Nat.sub_add_cancel hp,ret]

theorem tape_injective {S T : Finset (Fin (n+1))} (e : tape S=tape T) : S=T := by
  ext x
  obtain ⟨a,_,ar⟩ := period_spec (encode S) x
  obtain ⟨b,_,br⟩ := period_spec (encode T) x
  let q := period (encode S) x * period (encode T) x
  have hp : 0<q := Nat.mul_pos a b
  have p : (encode S)^[q] x=x := by
    unfold q
    rw [Function.iterate_mul]
    exact Function.iterate_fixed ar _
  have z : (encode T)^[q] x=x := by
    unfold q
    rw [Nat.mul_comm,Function.iterate_mul]
    exact Function.iterate_fixed br _
  rw [mask_mem S x q hp p,mask_mem T x q hp z,e]

#print axioms key_injective
#print axioms tape_sorted
#print axioms sorted_unique
#print axioms tape_injective
end
end Valley
