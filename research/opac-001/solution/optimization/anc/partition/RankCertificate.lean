import RankGaussian
namespace OPAC.Durfee.Start
open PF
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

def cell (i : Nat) (n : Int) : Bool := decide
  (clear 5 (model i) n = if n<70 then 1440*evalG i (n-offset i) else 0)

theorem cert1 : ∀ n ∈ List.range 250, cell 1 n=true := by decide +kernel
theorem cert2 : ∀ n ∈ List.range 250, cell 2 n=true := by decide +kernel
theorem cert3 : ∀ n ∈ List.range 250, cell 3 n=true := by decide +kernel
theorem cert4 : ∀ n ∈ List.range 250, cell 4 n=true := by decide +kernel
theorem cert5 : ∀ n ∈ List.range 250, cell 5 n=true := by decide +kernel

theorem certify (i : Nat) (l : 1≤i) (r : i≤5) : ∀ n ∈ List.range 250, cell i n=true := by
  have h : i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact cert1
  · exact cert2
  · exact cert3
  · exact cert4
  · exact cert5
theorem proof (i : Nat) (l : 1≤i) (r : i≤5) (n : Int) :
    clear 5 (model i) n = 1440*g i (n-offset i) := by
  have v (t : Int) (h : 0≤t) (k : t<250) :
      clear 5 (model i) t = if t<70 then 1440*g i (t-offset i) else 0 := by
    have u := certify i l r t.toNat (List.mem_range.mpr (by omega))
    unfold cell at u
    rw [Int.toNat_of_nonneg h] at u
    have j := of_decide_eq_true u
    rw [j];split
    · rw [calcG i l _ (by unfold offset;omega)]
    · rfl
  by_cases a : n<0
  · rw [clearLow _ (neg i) n a,support i l r n (Or.inr a),Int.mul_zero]
  by_cases b : n<70
  · rw [v n (by omega) (by omega),ite_eq_left b]
  have d := vanish (afterClear i) (by intro t lt ht;rw [v t (by omega) ht,ite_eq_right (by omega)])
  rw [d n (by omega),support i l r n (Or.inl (by omega)),Int.mul_zero]
#print axioms proof
end OPAC.Durfee.Start
