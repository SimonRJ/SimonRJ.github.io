import Layers
import Band

/-!
An allocation term is a product of intervals from symmetric factor expansions.
All centers are doubled, so no division by two occurs in the proof.
-/
namespace OddLayers
open Finset
abbrev ZRow := ℤ → ℤ

structure Centered (c : ℤ) (v : ZRow) : Prop where
  nonneg : ∀ j, 0 ≤ v j
  sym : ∀ j, v (c-j) = v j
  rises : ∀ j, 2*j+1 ≤ c → v j ≤ v (j+1)

def atom : ZRow := fun j => if j = 0 then 1 else 0

theorem atomCentered : Centered 0 atom := by
  constructor
  · intro j; unfold atom; split <;> omega
  · intro j; unfold atom; split_ifs <;> omega
  · intro j hj; unfold atom; split_ifs <;> omega

theorem Centered.falls {c : ℤ} {v : ZRow} (h : Centered c v)
    (j : ℤ) (hj : c ≤ 2*j+1) : v (j+1) ≤ v j := by
  have u := h.rises (c-(j+1)) (by omega)
  rwa [show c-(j+1)+1=c-j by omega,h.sym,h.sym] at u

theorem Centered.inward {c : ℤ} {v : ZRow} (h : Centered c v)
    (i j : ℤ) (le : i ≤ j) (lo : i+j ≤ c) : v i ≤ v j := by
  have path : ∀ (n : ℕ), 2*(i+n) ≤ c → v i ≤ v (i+n) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have u := h.rises (i+n) (by omega)
      rw [show i+((n+1 : ℕ):ℤ) = i+n+1 by omega]
      exact (ih (by omega)).trans u
  by_cases b : 2*j ≤ c
  · have u := path (j-i).toNat (by omega)
    rwa [show i+((j-i).toNat:ℤ)=j by omega] at u
  have u := path (c-j-i).toNat (by omega)
  rwa [show i+((c-j-i).toNat:ℤ)=c-j by omega,h.sym] at u

/-- Product with the interval of coefficients supported on [a,a+n]. -/
def block (a : ℤ) (n : ℕ) (v : ZRow) : ZRow :=
  fun j => ∑ t ∈ range (n+1), v (j-a-t)

theorem blockDiff (a : ℤ) (n : ℕ) (v : ZRow) (j : ℤ) :
    block a n v (j+1) - block a n v j = v (j+1-a) - v (j-a-n) := by
  unfold block
  rw [sum_range_succ', sum_range_succ (fun t : ℕ => v (j-a-t))]
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,sub_zero,
    show ∀ t : ℤ, j+1-a-(t+1)=j-a-t from fun t => by omega]
  omega

theorem Centered.blockCentered {c : ℤ} {v : ZRow} (h : Centered c v)
    (a : ℤ) (n : ℕ) : Centered (c+2*a+n) (block a n v) := by
  constructor
  · intro j; apply sum_nonneg; intro t _; exact h.nonneg _
  · intro j
    unfold block
    rw [← sum_range_reflect (fun t : ℕ => v (j-a-t))]
    apply sum_congr rfl
    intro t ht
    have b := mem_range.mp ht
    rw [show c+2*a+n-j-a-t=c-(j-a-((n+1-1-t:ℕ):ℤ)) by omega,h.sym]
  · intro j hj
    apply sub_nonneg.mp
    rw [blockDiff]
    exact sub_nonneg.mpr (h.inward _ _ (by omega) (by omega))

/-- A product of superlevel intervals. The three indices count total occupancy,
the number of factors supplying the hook division, and occupied singletons. -/
inductive Term (k : ℕ) : ℕ → ℕ → ℕ → ZRow → Prop
  | unit : Term k 0 0 0 atom
  | level {s q b t d i j n : ℕ} {a : ℤ} {v : ZRow} :
      Term k s q b v → Allowed k i j → 0 < t → d ≤ 1 →
      2*a+n=((i:ℤ)+j+1)*t-d →
      Term k (s+t) (q+d) b (block a n v)
  | single {s q b t d i n : ℕ} {a : ℤ} {v : ZRow} :
      Term k s q b v → (evenDeg i = k ∨ evenDeg i = k+1) → 0 < t → d ≤ 1 →
      2*a+n=2*(evenDeg i:ℤ)*t+(2*(i:ℤ)+1-2*(evenDeg i:ℤ))-d →
      Term k (s+t) (q+d) (b+1) (block a n v)

theorem Term.location {k s q b : ℕ} {v : ZRow} (h : Term k s q b v) :
    ∃ c : ℤ, Centered c v ∧
      2*(k:ℤ)*s-q-b ≤ c ∧ c ≤ 2*((k:ℤ)+1)*s-q+b := by
  induction h with
  | unit => exact ⟨0,atomCentered,by simp⟩
  | @level s q b t d i j n a v term ok _ _ center ih =>
    obtain ⟨c,hv,hlo,hhi⟩ := ih
    refine ⟨_,hv.blockCentered a n,?_⟩
    unfold Allowed at ok
    have m : 2*(k:ℤ)*t ≤ ((i:ℤ)+j+1)*t := by
      apply mul_le_mul_of_nonneg_right <;> omega
    have M : ((i:ℤ)+j+1)*t ≤ 2*((k:ℤ)+1)*t := by
      apply mul_le_mul_of_nonneg_right <;> omega
    push_cast
    constructor <;> linarith only [center,hlo,hhi,m,M]
  | @single s q b t d i n a v term ok _ _ center ih =>
    obtain ⟨c,hv,hlo,hhi⟩ := ih
    refine ⟨_,hv.blockCentered a n,?_⟩
    have m : 2*(k:ℤ)*t ≤ 2*(evenDeg i:ℤ)*t := by
      apply mul_le_mul_of_nonneg_right <;> omega
    have M : 2*(evenDeg i:ℤ)*t ≤ 2*((k:ℤ)+1)*t := by
      apply mul_le_mul_of_nonneg_right <;> omega
    have err : -1 ≤ 2*(i:ℤ)+1-2*(evenDeg i:ℤ) ∧
        2*(i:ℤ)+1-2*(evenDeg i:ℤ) ≤ 1 := by
      unfold evenDeg; split <;> omega
    push_cast
    constructor <;> linarith only [center,hlo,hhi,m,M,err.1,err.2]

/-- A nonnegative superposition of products with exactly one hook division
and at most one occupied singleton in each product. -/
def Expanded (k s : ℕ) (m : ℕ → ℤ) : Prop :=
  ∃ (N : ℕ) (v : ℕ → ZRow) (w : ℕ → ℤ),
    (∀ n < N, 0 ≤ w n ∧ ∃ b ≤ 1, Term k s 1 b (v n)) ∧
    ∀ i : ℕ, m i = ∑ n ∈ range N, w n * v n i

theorem expandedTurn (k s : ℕ) (m : ℕ → ℤ) (h : Expanded k s m)
    (central : ∀ i, (2*k+1)*s ≤ 2*i+s → 2*i ≤ (2*k+1)*s+s →
      m (i-1)*m (i+1) < m i*m i) : Band.Unimodal m := by
  obtain ⟨N,v,w,terms,eq⟩ := h
  refine Band.oddBand m k s ?_ ?_ ?_ central
  · intro i
    rw [eq]
    apply sum_nonneg
    intro n hn
    obtain ⟨hw,b,_,hb⟩ := terms n (mem_range.mp hn)
    obtain ⟨_,hv,_,_⟩ := hb.location
    exact mul_nonneg hw (hv.nonneg _)
  · intro i hi
    rw [eq,eq]
    apply sum_le_sum
    intro n hn
    obtain ⟨hw,b,hb,term⟩ := terms n (mem_range.mp hn)
    obtain ⟨c,hv,lo,_⟩ := term.location
    rw [Nat.cast_one] at lo
    have l : (i:ℤ)+2 ≤ (k:ℤ)*s := by exact_mod_cast (show i+2≤k*s by omega)
    rw [Nat.cast_succ]
    apply mul_le_mul_of_nonneg_left _ hw
    exact hv.rises _ (by linarith only [lo,l,show (b:ℤ) ≤ 1 by omega])
  · intro i hi
    rw [eq,eq]
    apply sum_le_sum
    intro n hn
    obtain ⟨hw,b,hb,term⟩ := terms n (mem_range.mp hn)
    obtain ⟨c,hv,_,top⟩ := term.location
    rw [Nat.cast_one] at top
    have l : (k:ℤ)*s+s ≤ i := by exact_mod_cast hi
    rw [Nat.cast_succ]
    apply mul_le_mul_of_nonneg_left _ hw
    exact hv.falls _ (by linarith only [top,l,show (b:ℤ) ≤ 1 by omega])

#print axioms Centered.blockCentered
#print axioms Term.location
#print axioms expandedTurn
end OddLayers
