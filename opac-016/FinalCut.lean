import Obstructions

/-!
Sections 20 and 21. A partition is encoded by a finite set A of active sizes
and a multiplicity assignment n. Deleting whole blocks restricts A, keeping n
fixed. All analytic and character-theoretic assumptions are displayed in Rules.
-/
namespace FinalCut
open Finset AllBands Through32
set_option maxHeartbeats 1500000

def C (S K : ℕ) := 8*S*(K+S)+K+2
def M (S K : ℕ) := C S K + 2*S+1
def R₀ (K : ℕ) := 512*K^2
def E (S K : ℕ) := (R₀ K)^2*S
def D₀ (S K : ℕ) :=
  max (max 100 (100*E S K)) (max (512*(M S K)^2*S) (1000*C S K))
def cutoff (S K : ℕ) := 12*(D₀ S K)^2

def mass (n : ℕ → ℕ) (A : Finset ℕ) := ∑ r ∈ A, r*n r
def width (n : ℕ → ℕ) (r : ℕ) := (r-3)*n r
def rest (A : Finset ℕ) := A.filter (fun r => r≠5)
def odds (A : Finset ℕ) := (rest A).filter (fun r => r%2=1)
def evens (A : Finset ℕ) := (rest A).filter (fun r => ¬ r%2=1)
def fives (n : ℕ → ℕ) (A : Finset ℕ) := if 5 ∈ A then n 5 else 0

def Minimal (Bad : Finset ℕ → Prop) (A : Finset ℕ) :=
  Bad A ∧ ∀ B, B ⊂ A → ¬Bad B

/-- The variance v is in units of twelve times the variance of the complementary
hook row. The small-strip bound is parameterized by K at the chosen S. -/
structure Conditions (S K : ℕ) (m : Rows) (n : ℕ → ℕ) (Bad : Finset ℕ → Prop) : Prop where
  remove : ∀ A, Bad A → ∀ r ∈ rest A,
    (r < 13 ∨ n r < 2 ∨ (r%2=0 ∧ Required m r (n r))) → Bad (A.erase r)
  small : ∀ r, 13 ≤ r → 2 ≤ n r → n r ≤ 32 → Required m r (n r)
  longEven : ∀ r, r%2=0 → R₀ K ≤ r → 13 ≤ r → 33 ≤ n r → n r ≤ S →
    Required m r (n r)
  shortList : ∀ A, Minimal Bad A → 2 ≤ (rest A).card
  longFive : ∀ A, Bad A → 5 ∈ A → mass n (rest A)+1 < 2*n 5 → Bad (A.erase 5)
  moments : ∀ A, Minimal Bad A → 2 ≤ (rest A).card →
    ∀ r ∈ odds A, (∀ x ∈ odds A, width n x ≤ width n r) →
    let d := (width n r : ℚ)
    let e := (mass n (evens A) : ℚ)
    ∃ v : ℚ, v ≤ (3/4+9/320+1/256)*d^2+3*e^2 ∧
      (Required m r (n r) → (4/5)*((d-2)^2-1) ≤ v) ∧
      (¬Required m r (n r) → 33 ≤ n r → n r ≤ S →
        512*(M S K)^2*S ≤ width n r →
        ∃ c : ℕ, c ≤ C S K ∧ (4/5)*((d-2*c+1)^2-1) ≤ v)

structure Rules (S K : ℕ) (m : Rows) (n : ℕ → ℕ) (Bad : Finset ℕ → Prop) : Prop
    extends Conditions S K m n Bad where
  uniform : ∀ r, 13 ≤ r → S < n r → Required m r (n r)

variable {S K : ℕ} {m : Rows} {n : ℕ → ℕ} {Bad : Finset ℕ → Prop} {A : Finset ℕ}

theorem limits (S K : ℕ) :
    100 ≤ D₀ S K ∧ 100*E S K ≤ D₀ S K ∧ 512*(M S K)^2*S ≤ D₀ S K ∧
      1000*C S K ≤ D₀ S K := by unfold D₀;omega

theorem afterRemoval (h : Rules S K m n Bad) (b : Minimal Bad A)
    (r : ℕ) (hr : r ∈ rest A) :
    13 ≤ r ∧ 2 ≤ n r ∧ (r%2=0 → ¬Required m r (n r)) := by
  have z : ¬(r < 13 ∨ n r < 2 ∨ (r%2=0 ∧ Required m r (n r))) := by
    intro t
    exact b.2 _ (erase_ssubset (mem_filter.mp hr).1) (h.remove _ b.1 _ hr t)
  exact ⟨by omega,by omega,fun a p => z (Or.inr (Or.inr ⟨a,p⟩))⟩

theorem failedRange (h : Rules S K m n Bad) (b : Minimal Bad A)
    (r : ℕ) (hr : r ∈ rest A) (bad : ¬Required m r (n r)) :
    33 ≤ n r ∧ n r ≤ S := by
  obtain ⟨l,t,_⟩ := afterRemoval h b r hr
  have p : ¬n r ≤ 32 := fun u => bad (h.small r l t u)
  have q : ¬S < n r := fun u => bad (h.uniform r l u)
  omega

theorem evenWeight (h : Rules S K m n Bad) (b : Minimal Bad A) :
    mass n (evens A) ≤ E S K := by
  have e : ∀ r ∈ evens A, r < R₀ K ∧ n r ≤ S := by
    intro r hr
    obtain ⟨t,q⟩ := mem_filter.mp hr
    obtain ⟨l,_,ne⟩ := afterRemoval h b r t
    have p : r%2=0 := by omega
    obtain ⟨lo,up⟩ := failedRange h b r t (ne p)
    exact ⟨lt_of_not_ge (fun g => ne p (h.longEven r p g l lo up)),up⟩
  have incl : evens A ⊆ range (R₀ K) := fun r u => mem_range.mpr (e r u).1
  have card := card_le_card incl
  rw [card_range] at card
  have t := sum_le_card_nsmul (evens A) (fun r => r*n r) (R₀ K*S)
    (fun r hr => Nat.mul_le_mul (e r hr).1.le (e r hr).2)
  rw [smul_eq_mul] at t
  exact t.trans ((Nat.mul_le_mul_right _ card).trans_eq (by unfold E;ring))

theorem excludesPeak (h : Rules S K m n Bad) (b : Minimal Bad A)
    (r : ℕ) (hr : r ∈ odds A) (top : ∀ x ∈ odds A, width n x ≤ width n r) :
    width n r < D₀ S K := by
  by_contra! hd
  obtain ⟨a,e,t,c⟩ := limits S K
  have high : 100 ≤ width n r := a.trans hd
  have even : 100*mass n (evens A) ≤ width n r :=
    (Nat.mul_le_mul_left 100 (evenWeight h b)).trans (e.trans hd)
  obtain ⟨v,upper,good,bad⟩ := h.moments _ b (h.shortList A b) r hr top
  have hp : (100:ℚ) ≤ width n r := by exact_mod_cast high
  have ep : (100:ℚ)*mass n (evens A) ≤ width n r := by exact_mod_cast even
  by_cases g : Required m r (n r)
  · have t1 : 1500 ≤ width n r := by
      have tc := c.trans hd
      unfold C at tc
      omega
    have hc : (1000:ℚ)*(3/2) ≤ width n r := by
      have tt : (1500:ℚ) ≤ width n r := by exact_mod_cast t1
      linarith
    apply MinimalObstruction.variance _ _ _ v hp hc ep (by positivity) _ upper
    convert good g using 1
    ring
  obtain ⟨lo,up⟩ := failedRange h b r (mem_filter.mp hr).1 g
  obtain ⟨u,hu,lower⟩ := bad g lo up (t.trans hd)
  have hc : (1000:ℚ)*u ≤ width n r := by
    exact_mod_cast (Nat.mul_le_mul_left 1000 hu).trans (c.trans hd)
  exact MinimalObstruction.variance _ _ _ v hp hc ep (by positivity) lower upper

theorem oddWidth (h : Rules S K m n Bad) (b : Minimal Bad A)
    (r : ℕ) (hr : r ∈ odds A) : width n r < D₀ S K := by
  obtain ⟨p,hp,largest⟩ := exists_max_image (odds A) (width n) ⟨r,hr⟩
  exact lt_of_le_of_lt (largest r hr) (excludesPeak h b p hp largest)

theorem oddWeight (h : Rules S K m n Bad) (b : Minimal Bad A) :
    mass n (odds A) ≤ 2*(D₀ S K)^2 := by
  have e : ∀ r ∈ odds A, r < D₀ S K ∧ r*n r < 2*D₀ S K := by
    intro r hr
    obtain ⟨l,t,_⟩ := afterRemoval h b r (mem_filter.mp hr).1
    have small := oddWidth h b r hr
    unfold width at small
    have x := Nat.mul_le_mul_left (r-3) t
    have y := Nat.mul_le_mul_right (n r) (show 3 ≤ r-3 by omega)
    have z : r*n r=(r-3)*n r+3*n r := by rw [←Nat.add_mul,Nat.sub_add_cancel (by omega)]
    omega
  have incl : odds A ⊆ range (D₀ S K) := fun r u => mem_range.mpr (e r u).1
  have card := card_le_card incl
  rw [card_range] at card
  have t := sum_le_card_nsmul (odds A) (fun r => r*n r) (2*D₀ S K)
    (fun r hr => (e r hr).2.le)
  rw [smul_eq_mul] at t
  exact t.trans ((Nat.mul_le_mul_right _ card).trans_eq (by ring))

theorem restSplit (n : ℕ → ℕ) (A : Finset ℕ) :
    mass n (rest A) = mass n (odds A) + mass n (evens A) :=
  (sum_filter_add_sum_filter_not (rest A) (fun r => r%2=1) (fun r => r*n r)).symm

theorem totalSplit (n : ℕ → ℕ) (A : Finset ℕ) :
    mass n A = mass n (rest A) + 5*fives n A := by
  have h := sum_filter_add_sum_filter_not A (fun r => r=5) (fun r => r*n r)
  rw [sum_filter,sum_ite_eq'] at h
  unfold mass rest fives
  rw [mul_ite,mul_zero]
  exact h.symm.trans (add_comm _ _)

theorem minimalWeight (h : Rules S K m n Bad) (b : Minimal Bad A) :
    mass n A < cutoff S K := by
  obtain ⟨a,e,_⟩ := limits S K
  have five : 2*fives n A ≤ mass n (rest A)+1 := by
    unfold fives
    split
    · rename_i hv
      exact le_of_not_gt (fun h5 => b.2 _ (erase_ssubset hv) (h.longFive _ b.1 hv h5))
    omega
  rw [totalSplit]
  apply MinimalObstruction.weight _ _ _ _ a e _ five
  rw [restSplit]
  exact Nat.add_le_add (oddWeight h b) (evenWeight h b)

/-- Descent is by deletion of distinct sizes, never by decreasing multiplicities. -/
theorem descent (Bad : Finset ℕ → Prop) (A : Finset ℕ) (b : Bad A) :
    ∃ B ⊆ A, Minimal Bad B := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : ∀ B, B ⊂ A → ¬ Bad B
    · exact ⟨A,Subset.rfl,b,h⟩
    push_neg at h
    obtain ⟨B,sub,bad⟩ := h
    obtain ⟨T,small,minimal⟩ := ih B sub bad
    exact ⟨T,small.trans sub.1,minimal⟩

theorem boundedWitness (h : Rules S K m n Bad) (b : Bad A) :
    ∃ B ⊆ A, Bad B ∧ mass n B < cutoff S K := by
  obtain ⟨B,sub,hb⟩ := descent Bad A b
  exact ⟨B,sub,hb.1,minimalWeight h hb⟩

/-- A bounded-weight test suffices, with all earlier mathematical inputs explicit. -/
theorem finiteTest (h : Rules S K m n Bad)
    (tests : ∀ B, mass n B < cutoff S K → ¬ Bad B) :
    ∀ A, ¬Bad A := by
  intro A b
  obtain ⟨B,_,bad,lt⟩ := boundedWitness h b
  exact tests B lt bad

#print axioms evenWeight
#print axioms excludesPeak
#print axioms oddWeight
#print axioms minimalWeight
#print axioms descent
#print axioms boundedWitness
#print axioms finiteTest
end FinalCut

namespace FinalCut
open Finset AllBands
variable {S K : ℕ} {m : Rows} {n : ℕ → ℕ} {Bad : Finset ℕ → Prop} {A : Finset ℕ}

theorem boundedEntries (h : Rules S K m n Bad) (b : Minimal Bad A)
    (r : ℕ) (hr : r ∈ A) : r < cutoff S K ∧ n r < cutoff S K := by
  have t : r*n r ≤ mass n A :=
    single_le_sum (f := fun i => i*n i) (fun i _ => Nat.zero_le _) hr
  have u := lt_of_le_of_lt t (minimalWeight h b)
  by_cases hv : r=5
  · subst r
    have h0 := (limits S K).1
    have t0 : 100^2 ≤ D₀ S K ^ 2 := Nat.pow_le_pow_left h0 _
    unfold cutoff at *
    omega
  obtain ⟨l,p,_⟩ := afterRemoval h b r (mem_filter.mpr ⟨hr,hv⟩)
  have x := Nat.mul_le_mul_left r p
  have y := Nat.mul_le_mul_right (n r) l
  omega

def extend {N : ℕ} (v : Fin N → Fin N) (r : ℕ) : ℕ :=
  if hr : r < N then (v ⟨r,hr⟩).val else 0

/-- There are at most 2^N choices of support and N^N arrays of counts.
Only values on the active support can affect the failure predicate. -/
theorem finiteDomain {Fails : (ℕ → ℕ) → Finset ℕ → Prop}
    (rules : ∀ n, Rules S K m n (Fails n))
    (locality : ∀ n n' A, (∀ r ∈ A, n r = n' r) → Fails n A → Fails n' A)
    (tests : ∀ v : Fin (cutoff S K) → Fin (cutoff S K),
      ∀ B ⊆ range (cutoff S K), mass (extend v) B < cutoff S K → ¬ Fails (extend v) B) :
    ∀ n A, ¬ Fails n A := by
  intro n A bad
  obtain ⟨B,_,b⟩ := descent _ _ bad
  have p := boundedEntries (rules n) b
  let v : Fin (cutoff S K) → Fin (cutoff S K) :=
    fun i => ⟨n i % cutoff S K, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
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

#print axioms boundedEntries
#print axioms finiteDomain
end FinalCut
