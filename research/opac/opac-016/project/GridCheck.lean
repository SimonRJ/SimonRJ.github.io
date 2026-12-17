import GridCases
import TailProof
import Grid0
import Grid1
import Grid2
import Grid3
import Grid4
import Grid5
import Grid6
import Grid7

/-! The full polynomial table and the complete interval-mixture test.
No external certificate, real-number oracle or code generator is trusted. -/
namespace Grid
open TailData TailDrop
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem checked : table.all test = true := by
  simp only [table,List.all_cons,Bool.and_eq_true,List.all_nil]
  exact ⟨item0,item1,item2,item3,item4,item5,item6,item7,item8,item9,item10,item11,item12,item13,item14,item15,item16,item17,item18,item19,item20,item21,item22,item23,item24,item25,item26,item27,item28,item29,item30,item31,item32,item33,item34,item35,item36,item37,item38,item39,item40,item41,item42,item43,item44,item45,item46,item47,item48,item49,item50,item51,item52,item53,item54,item55,True.intro⟩

theorem valid (r : Record) (hr : r ∈ table) : Valid r F :=
  toValid r hr (List.all_eq_true.mp checked r hr)

theorem verifiedDrop {ι : Type*} (S : Finset ι) (mass Z : ι → F)
    (m t z y u : F)
    (hn : ∀ i ∈ S, 0 ≤ mass i) (hm : |m| ≤ 11/100)
    (ht : 19/10 ≤ t) (hu : 3/5 ≤ u)
    (hz : z ≤ 2*t+137/1000) (sep : t+u ≤ z)
    (zlo : 2*t-137/1000 ≤ z)
    (my : m < y) (yl : y ≤ threshold)
    (errors : ∀ j ≤ 8, |moments S mass Z m j - ref j| ≤ eps j)
    (pl : (avg S mass (fun i => tailTerm m y (Z i))-1/2000) *
      avg S mass (fun i => tailTerm m (z-u) (Z i)) ≤
        (avg S mass (fun i => tailTerm m t (Z i)))^2) :
    2 * avg S mass (fun i => closedCell m z (Z i)) ≤
        avg S mass (fun i => openCell m t (Z i)) := by
  exact tailConclusion S mass Z m t z y u valid hn hm ht hu hz sep zlo my yl errors pl

#print axioms checked
#print axioms valid
#print axioms verifiedDrop
end Grid
