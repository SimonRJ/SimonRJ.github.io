import RankBase
namespace OPAC.Durfee.Start
open PF
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

/-- Base 1000 values are checked by the Gaussian binomial recursion. -/
def encoded : Nat → Nat → Nat
| 0,0 => 1
| 1,0 => 1
| 1,1 => 1
| 2,0 => 1
| 2,1 => 1001
| 2,2 => 1
| 3,0 => 1
| 3,1 => 1001001
| 3,2 => 1001001
| 3,3 => 1
| 4,0 => 1
| 4,1 => 1001001001
| 4,2 => 1001002001001
| 4,3 => 1001001001
| 4,4 => 1
| 5,0 => 1
| 5,1 => 1001001001001
| 5,2 => 1001002002002001001
| 5,3 => 1001002002002001001
| 5,4 => 1001001001001
| 6,0 => 1
| 6,1 => 1001001001001001
| 6,2 => 1001002002003002002001001
| 6,3 => 1001002003003003003002001001
| 6,4 => 1001002002003002002001001
| 7,0 => 1
| 7,1 => 1001001001001001001
| 7,2 => 1001002002003003003002002001001
| 7,3 => 1001002003004004005004004003002001001
| 7,4 => 1001002003004004005004004003002001001
| 8,0 => 1
| 8,1 => 1001001001001001001001
| 8,2 => 1001002002003003004003003002002001001
| 8,3 => 1001002003004005006006006006005004003002001001
| 8,4 => 1001002003005005007007008007007005005003002001001
| 9,0 => 1
| 9,1 => 1001001001001001001001001
| 9,2 => 1001002002003003004004004003003002002001001
| 9,3 => 1001002003004005007007008008008007007005004003002001001
| 9,4 => 1001002003005006008009011011012011011009008006005003002001001
| 10,0 => 1
| 10,1 => 1001001001001001001001001001
| 10,2 => 1001002002003003004004005004004003003002002001001
| 10,3 => 1001002003004005007008009010010010010009008007005004003002001001
| 10,4 => 1001002003005006009010013014016016018016016014013010009006005003002001001
| 11,0 => 1
| 11,1 => 1001001001001001001001001001001
| 11,2 => 1001002002003003004004005005005004004003003002002001001
| 11,3 => 1001002003004005007008010011012012013012012011010008007005004003002001001
| 11,4 => 1001002003005006009011014016019020023023024023023020019016014011009006005003002001001
| _,_ => 0

def tab (a b : Nat) (n : Int) : Int :=
  if n<0 then 0 else ((encoded a b / 1000^n.toNat %1000 : Nat):Int)
theorem bases : ∀ j ∈ List.range 5, ∀ n ∈ List.range 70,
    tab 0 j n=(if j=0 ∧ (n:Int)=0 then 1 else 0) := by decide +kernel
theorem empty : ∀ i ∈ List.range 11, ∀ n ∈ List.range 70,
    tab (i+1) 0 n=unit n := by decide +kernel
def recurrence (a b : Nat) (n : Int) := decide
  (tab (a+1) (b+1) n = tab a b n + tab a (b+1) (n-(b+1:Nat)))
theorem small : ∀ i ∈ List.range 11, ∀ j ∈ List.range 4, ∀ n ∈ List.range 70,
    recurrence i j n=true := by decide +kernel

theorem fast (a b : Nat) (n : Int) (ha : a≤11) (hb : b≤4) (hn : n<70) :
    gauss a b n = tab a b n := by
  induction a generalizing b n with
  | zero =>
    by_cases l : n<0
    · rw [zeroG _ _ _ (Or.inr l),tab,ite_eq_left l]
    have e := bases b (List.mem_range.mpr (by omega)) n.toNat (List.mem_range.mpr (by omega))
    rw [Int.toNat_of_nonneg (by omega)] at e;exact e.symm
  | succ a ih =>
    by_cases l : n<0
    · rw [zeroG _ _ _ (Or.inr l),tab,ite_eq_left l]
    cases b with
    | zero =>
      have e := empty a (List.mem_range.mpr ha) n.toNat (List.mem_range.mpr (by omega))
      rw [Int.toNat_of_nonneg (by omega)] at e;exact e.symm
    | succ b =>
      have v := small a (List.mem_range.mpr ha) b (List.mem_range.mpr hb)
        n.toNat (List.mem_range.mpr (by omega))
      rw [Int.toNat_of_nonneg (by omega)] at v
      simp only [gauss]
      rw [ih _ _ (by omega) (by omega) hn,ih _ _ (by omega) hb (by omega)]
      exact (of_decide_eq_true v).symm

def evalG (i : Nat) (t : Int) := delta i (delta i (tab 11 (5-i))) t
theorem calcG (i : Nat) (e : 1≤i) (t : Int) (ht : t<70) :
    g i t=evalG i t := by
  simp only [g,delta,evalG]
  rw [fast _ _ _ (by decide) (by omega) ht,fast _ _ _ (by decide) (by omega) (by omega),
      fast _ _ _ (by decide) (by omega) (by omega)]
#print axioms calcG
end OPAC.Durfee.Start
