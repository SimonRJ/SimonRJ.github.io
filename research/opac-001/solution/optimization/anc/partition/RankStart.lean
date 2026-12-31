import RankCones
namespace OPAC.Durfee.Start
open PF
set_option maxHeartbeats 16000000
set_option maxRecDepth 10000

def target (t m : Int) := if m=0 ∧ t=1 then (-1:Int) else if t=0 then 1 else 0

theorem short (t : Nat) (h : t<100) (m : Nat) (k : m<t+2) :
    1440*target t m≤sum5 t m := by
  have v : ∀ s ∈ List.range 100, ∀ i ∈ List.range (s+2),
      1440*target s i≤sum5 s i := by decide +kernel
  exact v t (List.mem_range.mpr h) m (List.mem_range.mpr k)

theorem lowerBound (t m : Int) (p : 0≤m) : 1440*target t m≤sum5 t m := by
  by_cases h : t<0
  · unfold sum5 target
    rw [neg 1 _ h,neg 2 _ (by omega),neg 3 _ (by omega),neg 4 _ (by omega),neg 5 _ (by omega)]
    grind
  by_cases w : 100≤t
  · have l := longRange m t p w
    unfold target;grind
  by_cases v : m<t+2
  · have u := short t.toNat (by omega) m.toNat (by omega)
    rwa [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg p] at u
  have u := short t.toNat (by omega) (t.toNat+1) (by omega)
  rw [Int.natCast_succ,Int.toNat_of_nonneg (by omega)] at u
  have q (s : Int) (l : t<s) : sum5 t s=model 1 t := by
    unfold sum5
    rw [neg 2 _ (by omega),neg 3 _ (by omega),neg 4 _ (by omega),neg 5 _ (by omega)]
    omega
  rw [q (t+1) (by omega)] at u
  rw [q m (by omega),show target t m=target t (t+1) by unfold target;split <;> split <;> omega]
  exact u
#print axioms lowerBound
end OPAC.Durfee.Start
