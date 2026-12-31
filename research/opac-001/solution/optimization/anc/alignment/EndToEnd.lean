import OptimalExec
namespace OPAC.Engine
open OPAC.Port OPAC.Fibre OPAC.Variation.Perm OPAC.Variation
variable {n h k : Nat}
def Realizes (n h : Nat) (r : Bool) (A : World (Part n)) (e : Int) : Prop :=
  ∃ (F : Bij (Part n) (Part n)) (l : Variation.Perm.Laws A h F), Attains l e ∧
    (∀ x t, Fibre.run F.f x t=x ↔ t%(2*h+1)=0) ∧
    (∀ x : Part n, ∀ f : Bool,
      (execute r f h x.val).1=some (if f then F.f x else F.g x).val ∧
      (execute r f h x.val).2≤OPAC.Engine.total n) ∧
    (∀ {G}, (u : Variation.Perm.Laws A h G) → Lower u e)

theorem realizes {r : Bool} {e : Int} (v : 2≤n) (big : 2≤h)
    (c : Coefficients (world r v) h e)
    (lo : ∀ {G}, (u : Variation.Perm.Laws (world r v) h G) → Lower u e) :
    Realizes n h r (world r v) e := by
  let s := setting v (by omega : 0<h) c
  refine ⟨s.perm,s.laws,s.optimal big c (lo _),s.exactPeriod,?_,lo⟩
  intro x f;cases f
  · exact s.actual false x
  · exact s.actual true x

theorem rankEndToEnd (prog : (h=2 ∧ n=5*k+4) ∨ (h=3 ∧ n=7*k+5)) :
    Realizes n h true (Crank.rankWorld n) (rankE (modulus h) n) :=
  realizes (r:=true) (by omega : 2≤n) (by omega : 2≤h)
    (rankCoefficients prog (Tail.rankMonotone n)) (fun l => rankLower prog l)

theorem crankEndToEnd (pos : 1≤k)
    (prog : (h=2 ∧ n=5*k+4) ∨ (h=3 ∧ n=7*k+5) ∨ (h=5 ∧ n=11*k+6)) :
    Realizes n h false (Crank.ordinary (show 2≤n by omega)) (crankE k) := by
  have v : 2≤n := by omega
  exact realizes (r:=false) v (by omega : 2≤h)
    (actualCrank v pos prog (Crank.Tail.decreasing v)) (fun l => crankLower v pos prog l)
#print axioms rankEndToEnd
#print axioms crankEndToEnd
end OPAC.Engine

namespace OPAC.Engine
open PartitionDP
set_option maxHeartbeats 1200000
theorem polynomial (n : Nat) :
    total n = 18*n^11 + 180*n^10 + 810*n^9 + 2160*n^8 + 3807*n^7 +
      4716*n^6 + 4299*n^5 + 3000*n^4 + 1694*n^3 + 1036*n^2 + 762*n + 283 := by
  unfold total budget envelope conversion actionCost setup cost states
  grind
#print axioms polynomial
end OPAC.Engine
