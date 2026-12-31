import CoreMaskPositive
import CoreLocalTickets
import CoreMono
import DissectLarge
namespace OPAC.Core.Charges.Comp.LP

/-- The bounded part of the local injection. Its image must avoid the
mark used in the complementary unbounded part. -/
structure SmallRepair where
  f : Bool → Bool → Obj → Ticket
  spec : ∀ (p e : Bool), (e=true → p=false) → ∀ z : Obj, deficit z → near p z →
     unused p e (bg (!p) true z.1) (wt z+1) (f p e z) ∧ ¬farMark (f p e z)
  inj : ∀ (p e : Bool), (e=true → p=false) → ∀ x y : Obj, deficit x → near p x →
     deficit y → near p y → f p e x=f p e y → x=y

def assemble (s : SmallRepair) : Repair where
  defect p e x := if near p x then s.f p e x else large p x
  spec := by
    intro p e h z d
    split
    · rename_i q;exact (s.spec p e h z d q).1
    · rename_i q;exact (large_spec p e z d q).1
  inj := by
    intro p e h x y a b u
    by_cases q : near p x <;> by_cases r : near p y
    · rw [ite_eq_left q,ite_eq_left r] at u
      exact s.inj p e h x y a q b r u
    · rw [ite_eq_left q,ite_eq_right r] at u
      have n := (s.spec p e h x a q).2
      rw [u] at n
      exact False.elim (n (large_spec p e y b r).2)
    · rw [ite_eq_right q,ite_eq_left r] at u
      have n := (s.spec p e h y b r).2
      rw [←u] at n
      exact False.elim (n (large_spec p e x a q).2)
    · rw [ite_eq_right q,ite_eq_right r] at u
      exact large_inj p x y a q b r u

theorem localProof (s : SmallRepair) : Local := by
  obtain ⟨a,b,c⟩ := localThree (assemble s)
  exact ⟨a,b,c,bm,cm⟩

theorem combined (s : SmallRepair) : Compensated :=
  compensated (localProof s) relaxed

theorem latticeProof (s : SmallRepair) : LatticePositivity :=
  sufficient (fun _ h => positive regular (combined s) h)

#print axioms assemble
#print axioms combined
#print axioms latticeProof
end OPAC.Core.Charges.Comp.LP
