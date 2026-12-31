import CrankCompute
/-! Direct verification of adjacent crank inequalities in the remaining
finite interval. The unbounded Ji--Zang input starts at 130 here. -/
namespace OPAC.Crank.Tail
def comparison (n : Nat) :=
  (List.range (n-1)).all (fun m => decide (mass n (m+1)≤mass n m))
set_option maxHeartbeats 30000000
set_option maxRecDepth 250000

theorem from44 : ∀ i : Fin 11, comparison (44+i.val)=true := by decide +kernel
theorem from55 : ∀ i : Fin 11, comparison (55+i.val)=true := by decide +kernel
theorem from66 : ∀ i : Fin 11, comparison (66+i.val)=true := by decide +kernel
theorem from77 : ∀ i : Fin 11, comparison (77+i.val)=true := by decide +kernel
theorem from88 : ∀ i : Fin 11, comparison (88+i.val)=true := by decide +kernel
theorem from99 : ∀ i : Fin 11, comparison (99+i.val)=true := by decide +kernel
theorem from110 : ∀ i : Fin 11, comparison (110+i.val)=true := by decide +kernel
theorem from121 : ∀ i : Fin 9, comparison (121+i.val)=true := by decide +kernel

theorem comparisons (n : Nat) (h : 44≤n) (l : n<130) : comparison n=true := by
  by_cases a44 : n<55
  · have t := from44 ⟨n-44,by omega⟩;dsimp only at t;rw [show 44+(n-44)=n by omega] at t;exact t
  by_cases a55 : n<66
  · have t := from55 ⟨n-55,by omega⟩;dsimp only at t;rw [show 55+(n-55)=n by omega] at t;exact t
  by_cases a66 : n<77
  · have t := from66 ⟨n-66,by omega⟩;dsimp only at t;rw [show 66+(n-66)=n by omega] at t;exact t
  by_cases a77 : n<88
  · have t := from77 ⟨n-77,by omega⟩;dsimp only at t;rw [show 77+(n-77)=n by omega] at t;exact t
  by_cases a88 : n<99
  · have t := from88 ⟨n-88,by omega⟩;dsimp only at t;rw [show 88+(n-88)=n by omega] at t;exact t
  by_cases a99 : n<110
  · have t := from99 ⟨n-99,by omega⟩;dsimp only at t;rw [show 99+(n-99)=n by omega] at t;exact t
  by_cases a110 : n<121
  · have t := from110 ⟨n-110,by omega⟩;dsimp only at t;rw [show 110+(n-110)=n by omega] at t;exact t
  have t := from121 ⟨n-121,by omega⟩;dsimp only at t;rw [show 121+(n-121)=n by omega] at t;exact t

theorem decreasingSmall {n : Nat} (v : 2≤n) (h : 44≤n) (l : n<130) : Decreasing v := by
  intro m u e
  have g := comparisons n h l
  have t := of_decide_eq_true (List.all_eq_true.mp g m.toNat (List.mem_range.mpr (by omega)))
  rw [massSpec _ _ l,massSpec _ _ l,Int.natCast_succ,show (m.toNat:Int)=m by omega] at t
  simpa only [M,Int.toNat_natCast,dite_eq_left v] using t

#print axioms decreasingSmall
end OPAC.Crank.Tail
