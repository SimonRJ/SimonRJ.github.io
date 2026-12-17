import Band
import Mathlib.Data.Finset.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi

/-!
Counts for a nonempty permutation of size n+1. Values and positions use
zero-based indices. Thus zero stands for the entry 1 in the question.
An initial descent segment of length k occupies the edges 0 through k-1.
-/
namespace Valley
open Finset
set_option maxHeartbeats 1000000
abbrev Value (n : ℕ) := Fin (n+1)
abbrev Perm (n : ℕ) := Equiv.Perm (Fin (n+1))

variable {n : ℕ}

/-- The descent set, stated directly using successive positions. -/
def Initial (σ : Perm n) (k : ℕ) : Prop :=
  k ≤ n ∧ ∀ i j : Fin (n+1), j.val = i.val+1 → (σ j < σ i ↔ i.val < k)

/-- Place selected entries in decreasing order, followed by unselected entries
in increasing order. Only the membership of the larger entry matters. -/
def Before (S : Finset (Fin (n+1))) (x y : Fin (n+1)) : Prop :=
  (y<x ∧ x∈S) ∨ (x<y ∧ y∉S)

instance (S : Finset (Fin (n+1))) (x y : Fin (n+1)) : Decidable (Before S x y) := by
  unfold Before
  infer_instance

theorem irrel (S : Finset (Fin (n+1))) (x : Fin (n+1)) : ¬ Before S x x := by
  simp [Before]

theorem total (S : Finset (Fin (n+1))) (x y : Fin (n+1)) (h : x ≠ y) :
    Before S x y ∨ Before S y x := by
  unfold Before
  rcases lt_or_gt_of_ne h with l|l
  · by_cases b : y ∈ S
    · exact Or.inr (Or.inl ⟨l,b⟩)
    exact Or.inl (Or.inr ⟨l,b⟩)
  · by_cases b : x ∈ S
    · exact Or.inl (Or.inl ⟨l,b⟩)
    exact Or.inr (Or.inr ⟨l,b⟩)

theorem trans (S : Finset (Fin (n+1))) (x y z : Fin (n+1))
    (a : Before S x y) (b : Before S y z) : Before S x z := by
  rcases a with ⟨h,p⟩|⟨h,p⟩ <;> rcases b with ⟨g,q⟩|⟨g,q⟩
  · exact Or.inl ⟨g.trans h,p⟩
  · rcases lt_or_ge x z with l|l
    · exact Or.inr ⟨l,q⟩
    have ne : z≠x := by rintro rfl; exact q p
    exact Or.inl ⟨lt_of_le_of_ne l ne,p⟩
  · exact (p q).elim
  · exact Or.inr ⟨h.trans g,q⟩

def earlier (S : Finset (Fin (n+1))) (x : Fin (n+1)) :=
  univ.filter (fun y => Before S y x)

@[simp] theorem mem_earlier (S : Finset (Fin (n+1))) (x y : Fin (n+1)) :
    y ∈ earlier S x ↔ Before S y x := by simp [earlier]

def rank (S : Finset (Fin (n+1))) (x : Fin (n+1)) : Fin (n+1) :=
  ⟨(earlier S x).card,by
    conv => rhs; rw [←card_fin (n+1)]
    apply card_lt_card
    apply (ssubset_iff_of_subset (subset_univ _)).mpr
    exact ⟨x,mem_univ _,by simp [irrel]⟩⟩

theorem rank_lt (S : Finset (Fin (n+1))) (x y : Fin (n+1)) (a : Before S x y) :
    rank S x < rank S y := by
  change (earlier S x).card < (earlier S y).card
  apply card_lt_card
  have sub : earlier S x ⊆ earlier S y := by
    intro z hz
    exact (mem_earlier _ _ _).mpr (trans _ _ _ _ ((mem_earlier _ _ _).mp hz) a)
  exact (ssubset_iff_of_subset sub).mpr ⟨x,(mem_earlier _ _ _).mpr a,by simp [irrel]⟩

theorem rank_iff (S : Finset (Fin (n+1))) (x y : Fin (n+1)) :
    rank S x < rank S y ↔ Before S x y := by
  refine ⟨fun h => ?_,rank_lt _ _ _⟩
  have ne : x≠y := fun e => h.ne (congrArg (rank S) e)
  exact (total S x y ne).resolve_right (fun u => (not_lt_of_ge (rank_lt S y x u).le) h)

theorem rank_bijective (S : Finset (Fin (n+1))) : Function.Bijective (rank S) := by
  have inj : Function.Injective (rank S) := by
    intro x y h
    by_contra t
    rcases total S x y t with l|l
    · exact (rank_lt _ _ _ l).ne h
    exact (rank_lt _ _ _ l).ne h.symm
  exact ⟨inj,Finite.injective_iff_surjective.mp inj⟩

/-- The permutation in one-line notation, inverse to the rank map. -/
noncomputable def encode (S : Finset (Fin (n+1))) : Perm n :=
  (Equiv.ofBijective (rank S) (rank_bijective S)).symm

theorem reverse_encode (S : Finset (Fin (n+1))) (x : Fin (n+1)) :
    (encode S).symm x = rank S x := rfl

theorem rank_encode (S : Finset (Fin (n+1))) (i : Fin (n+1)) :
    rank S (encode S i) = i := (encode S).symm_apply_apply _

theorem order_encode (S : Finset (Fin (n+1))) (i j : Fin (n+1)) (h : i<j) :
    Before S (encode S i) (encode S j) := by
  rw [←rank_iff,rank_encode,rank_encode]
  exact h

theorem erase_encode (S : Finset (Fin (n+1))) :
    encode (S.erase 0) = encode S := by
  apply Equiv.symm_bijective.injective
  apply Equiv.ext
  intro x
  rw [reverse_encode,reverse_encode]
  apply Fin.ext
  change (earlier (S.erase 0) x).card = (earlier S x).card
  congr 1
  ext y
  simp only [mem_earlier,Before,mem_erase]
  have hz : (0 : Fin (n+1)).val = 0 := rfl
  have h₁ : x < y → y≠0 := by omega
  have h₂ : y < x → x≠0 := by omega
  constructor
  · rintro (⟨a,_,p⟩|⟨a,p⟩)
    · exact Or.inl ⟨a,p⟩
    exact Or.inr ⟨a,fun t => p ⟨h₂ a,t⟩⟩
  · rintro (⟨a,p⟩|⟨a,p⟩)
    · exact Or.inl ⟨a,h₁ a,p⟩
    exact Or.inr ⟨a,fun t => p t.2⟩

theorem rank_zero (S : Finset (Fin (n+1))) :
    (rank S 0).val = (S.erase 0).card := by
  change (earlier S 0).card = _
  congr 1
  ext x
  simp only [mem_earlier,Before,mem_erase]
  have hz : (0 : Fin (n+1)).val = 0 := rfl
  constructor
  · rintro (⟨a,p⟩|⟨a,_⟩)
    · exact ⟨by omega,p⟩
    · omega
  · rintro ⟨a,p⟩
    exact Or.inl ⟨by omega,p⟩

theorem earlierSide (S : Finset (Fin (n+1))) (x : Fin (n+1)) :
    (rank S x).val < (S.erase 0).card ↔ x ∈ S.erase 0 := by
  rw [←rank_zero]
  change rank S x < rank S 0 ↔ _
  rw [rank_iff,mem_erase]
  unfold Before
  have hz : (0 : Fin (n+1)).val = 0 := rfl
  constructor
  · rintro (⟨h,p⟩|⟨h,_⟩)
    · exact ⟨by omega,p⟩
    omega
  rintro ⟨h,p⟩
  exact Or.inl ⟨by omega,p⟩

theorem minimum (S : Finset (Fin (n+1))) (j : Fin (n+1)) :
    encode S j = 0 ↔ j.val = (S.erase 0).card := by
  rw [←rank_zero,←Fin.ext_iff]
  constructor
  · intro h
    rw [←rank_encode S j,h]
  · intro h
    exact (encode S).symm.injective ((Equiv.symm_apply_apply _ _).trans h)

#print axioms rank_bijective
#print axioms erase_encode
#print axioms minimum
end Valley

namespace Valley
open Finset
set_option maxHeartbeats 1000000
variable {n k : ℕ} {σ : Perm n}

theorem initial_encoded (S : Finset (Fin (n+1))) :
    Initial (encode S) (S.erase 0).card := by
  have hz : (0 : Fin (n+1)).val = 0 := rfl
  refine ⟨by have h := (rank S 0).isLt;rw [rank_zero] at h;omega,?_⟩
  intro i j hj
  have h := order_encode S i j (by omega)
  have si := earlierSide S (encode S i)
  have sj := earlierSide S (encode S j)
  rw [rank_encode,mem_erase] at si sj
  constructor
  · intro d
    rcases h with ⟨_,p⟩|⟨g,_⟩
    · exact si.mpr ⟨by omega,p⟩
    exact (lt_asymm d g).elim
  intro a
  rcases h with ⟨u,_⟩|⟨u,b⟩
  · exact u
  by_cases t : j.val < (S.erase 0).card
  · exact (b (sj.mp t).2).elim
  have q := (minimum S j).mpr (by omega)
  omega

theorem Initial.monotone (h : Initial σ k) (i j : Fin (n+1)) (lt : i<j) :
    (j.val ≤ k → σ j < σ i) ∧ (k ≤ i.val → σ i < σ j) := by
  suffices claim : ∀ d, ∀ i j : Fin (n+1), i.val+d+1=j.val →
      (j.val ≤ k → σ j < σ i) ∧ (k ≤ i.val → σ i < σ j) from
    claim (j.val-i.val-1) i j (by omega)
  intro d
  induction d with
  | zero =>
    intro a b z
    have t := h.2 a b (by omega)
    have ne : σ a≠σ b := σ.injective.ne (by omega)
    constructor <;> intro p <;> omega
  | succ d ih =>
    intro a b z
    let c : Fin (n+1) := ⟨a.val+1,by omega⟩
    have hc : c.val=a.val+1 := rfl
    have first := h.2 a c hc
    have ne : σ a≠σ c := σ.injective.ne (by omega)
    obtain ⟨dec,inc⟩ := ih c b (by omega)
    constructor
    · intro l
      exact (dec l).trans (first.mpr (by omega))
    intro l
    exact lt_trans (by omega : σ a < σ c) (inc (by omega))

/-- Selected values are the entries in positions before k. -/
def prefixSet (σ : Perm n) (k : ℕ) : Finset (Fin (n+1)) :=
  univ.filter (fun x => (σ.symm x).val < k)

@[simp] theorem mem_prefix (σ : Perm n) (k : ℕ) (x : Fin (n+1)) :
    x ∈ prefixSet σ k ↔ (σ.symm x).val < k := by simp [prefixSet]

theorem prefix_card (σ : Perm n) (k : ℕ) (h : k≤n) :
    (prefixSet σ k).card = k := by
  have t : (prefixSet σ k).card = (range k).card := by
    apply card_bij (fun x _ => (σ.symm x).val)
    · intro x hx
      exact mem_range.mpr ((mem_prefix _ _ _).mp hx)
    · intro x _ y _ e
      exact σ.symm.injective (Fin.ext e)
    intro i hi
    have p := mem_range.mp hi
    let j : Fin (n+1) := ⟨i,by omega⟩
    refine ⟨σ j,?_,?_⟩
    · rw [mem_prefix,σ.symm_apply_apply]
      exact p
    rw [σ.symm_apply_apply]
  exact t.trans (card_range k)

theorem Initial.before (h : Initial σ k) (x y : Fin (n+1)) :
    Before (prefixSet σ k) x y ↔ σ.symm x < σ.symm y := by
  let i := σ.symm x
  let j := σ.symm y
  have hi : σ i=x := σ.apply_symm_apply _
  have hj : σ j=y := σ.apply_symm_apply _
  simp only [Before,mem_prefix]
  change (y<x ∧ i.val<k ∨ x<y ∧ ¬j.val<k) ↔ i<j
  rcases lt_trichotomy i j with u|u|u
  · have t := h.monotone i j u
    rw [hi,hj] at t
    have ne : x≠y := by rw [←hi,←hj];exact σ.injective.ne u.ne
    omega
  · rw [u,hj] at hi
    omega
  · have t := h.monotone j i u
    rw [hi,hj] at t
    omega

theorem Initial.encode_prefix (h : Initial σ k) : encode (prefixSet σ k) = σ := by
  apply Equiv.symm_bijective.injective
  ext x
  rw [reverse_encode]
  change (earlier (prefixSet σ k) x).card = (σ.symm x).val
  have eq : earlier (prefixSet σ k) x = prefixSet σ (σ.symm x).val := by
    ext y
    rw [mem_earlier,h.before,mem_prefix]
    rfl
  rw [eq,prefix_card σ _ (by omega)]

theorem prefix_encode (S : Finset (Fin (n+1))) :
    prefixSet (encode S) (S.erase 0).card = S.erase 0 := by
  ext x
  rw [mem_prefix,reverse_encode,earlierSide]

theorem Initial.minimum (h : Initial σ k) (i : Fin (n+1)) :
    σ i = 0 ↔ i.val = k := by
  have p : 0 ∉ prefixSet σ k := by
    intro u
    have t := (mem_prefix _ _ _).mp u
    let j : Fin (n+1) := ⟨k,by have := h.1;omega⟩
    have hj : j.val=k := rfl
    have d := (h.monotone (σ.symm 0) j (by omega)).1 (by omega)
    rw [σ.apply_symm_apply] at d
    have hz : (0 : Fin (n+1)).val=0 := rfl
    omega
  have a := Valley.minimum (prefixSet σ k) i
  rwa [h.encode_prefix,erase_eq_of_not_mem p,prefix_card _ _ h.1] at a

#print axioms initial_encoded
#print axioms Initial.monotone
#print axioms Initial.encode_prefix
#print axioms Initial.minimum
end Valley
