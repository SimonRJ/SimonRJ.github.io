import TailSelf

/-! Nonnegative central and interior coefficients for the twelve
progression entries below 39. The finite reductions use exact rank and
self-conjugate counts with the proved recurrences. -/
namespace OPAC.Tail

def cAux (N p : Nat) : Nat → Nat → Int
| 0,_ => 0
| k+1,m =>
  if N≤m+1 then 0 else
  aNum N m - aNum N (m+1) + cAux N p k (m+p)

theorem cAuxSpec (N p k m : Nat) (hp : p=5 ∨ p=7) (h : 4≤N) (f : N≤m+k) :
    cAux N p k m = C N p ((m:Int)+1-p) := by
  induction k generalizing m with
  | zero => rw [cAux,zeroRight N p hp h _ (by omega)]
  | succ k ih =>
    rw [cAux]
    split
    · rw [zeroRight N p hp h _ (by omega)]
    · rw [aNumSpec _ _ h,aNumSpec _ _ h,ih (m+p) (by omega),
        show ((m+p:Nat):Int)+1-p=(m:Int)+1 by omega, atRank N p m hp]

def cNum (N p i : Nat) := cAux N p N (i+p/2)

theorem cNumSpec (N p i : Nat) (hp : p=5 ∨ p=7) (h : 4≤N) :
    cNum N p i=centred N p i := by
  rw [cNum,cAuxSpec _ _ _ _ hp h (by omega),centred]
  congr 1
  omega

def surplus (N p : Nat) := cNum N p 0 - sNum N
def tight (N p : Nat) := decide (N≤2*p+p/2+2)

def smallTest (N p : Nat) : Bool :=
  decide (if tight N p then surplus N p=0 else 2≤surplus N p) &&
  (List.range N).all fun i =>
    decide (0≤cNum N p i ∧
      (i%p=0 ∧ i+p+p/2+2≤N → 2≤cNum N p i))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem smallTableChecked :
    (∀ k : Fin 7, smallTest (5*k.val+4) 5=true) ∧
    (∀ k : Fin 5, smallTest (7*k.val+5) 7=true) := by
  decide +kernel

theorem testOK (N p : Nat) (ok : admissible N p) (b : N<39) : smallTest N p=true := by
  rcases ok with ⟨rfl,q⟩|⟨rfl,q⟩
  · have t := smallTableChecked.1 ⟨N/5,by omega⟩
    change smallTest (5*(N/5)+4) 5=true at t
    rwa [show 5*(N/5)+4=N by omega] at t
  · have t := smallTableChecked.2 ⟨N/7,by omega⟩
    change smallTest (7*(N/7)+5) 7=true at t
    rwa [show 7*(N/7)+5=N by omega] at t

theorem smallCentre (N p : Nat) (ok : admissible N p) (b : N<39) :
    if N≤2*p+p/2+2 then centred N p 0=s N else (s N:Int)+2≤centred N p 0 := by
  have hp : p=5 ∨ p=7 := by unfold admissible at ok;omega
  have h : 4≤N := by unfold admissible at ok;omega
  have y := testOK N p ok b
  simp only [smallTest,Bool.and_eq_true] at y
  have g := of_decide_eq_true y.1
  rw [tight,surplus,cNumSpec _ _ _ hp h,sNumSpec] at g
  simp only [decide_eq_true_eq,Int.natCast_zero] at g
  split <;> split at g <;> omega

theorem smallRange (N p i : Nat) (ok : admissible N p) (b : N<39) (l : i<N) :
    0≤centred N p i ∧ (i%p=0 ∧ i+p+p/2+2≤N → 2≤centred N p i) := by
  have hp : p=5 ∨ p=7 := by unfold admissible at ok;omega
  have h : 4≤N := by unfold admissible at ok;omega
  have y := testOK N p ok b
  simp only [smallTest,Bool.and_eq_true] at y
  have e := y.2
  have r := of_decide_eq_true (List.all_eq_true.mp e i (List.mem_range.mpr l))
  rw [cNumSpec _ _ _ hp h] at r
  exact r

theorem smallPositive (N p : Nat) (ok : admissible N p) (b : N<39) (i : Int) :
    0≤centred N p i := by
  have hp : p=5 ∨ p=7 := by unfold admissible at ok;omega
  have h : 4≤N := by unfold admissible at ok;omega
  have q (m : Int) (l : 0≤m) : 0≤centred N p m := by
    by_cases u : m<N
    · have w := (smallRange N p m.toNat ok b (by omega)).1
      rwa [Int.toNat_of_nonneg l] at w
    · rw [centred,zeroRight N p hp h _ (by omega)];omega
  by_cases z : 0≤i
  · exact q i z
  · rw [←symmetry N p ok h i]
    exact q _ (by omega)

theorem smallInterior (N p : Nat) (ok : admissible N p) (b : N<39)
    (x : Int) (l : 2-(N:Int)+p≤x) (u : x≤(N:Int)-1-2*p)
    (r : x%p=((N:Int)-1)%p) : 2≤C N p x := by
  have h : 4≤N := by unfold admissible at ok;omega
  let i := x + (↑(p/2):Int)
  have q (m : Int) (z : m=i ∨ m= -i) (v : 0≤m) : 2≤centred N p m := by
    have w : m.toNat<N ∧ m.toNat%p=0 ∧ m.toNat+p+p/2+2≤N := by
      unfold i at z
      rcases ok with ⟨rfl,t⟩|⟨rfl,t⟩ <;> omega
    have e := (smallRange N p m.toNat ok b w.1).2 w.2
    rwa [Int.toNat_of_nonneg v] at e
  have a : centred N p i=C N p x := by unfold i centred;rw [Int.add_sub_cancel]
  rw [←a]
  by_cases z : 0≤i
  · exact q _ (.inl rfl) z
  · rw [←symmetry N p ok h i]
    exact q _ (.inr rfl) (by omega)

theorem smallAction (N p : Nat) (ok : admissible N p) (b : N<39) :
    ∃ u, Fibre.Laws (rankWorld N (by unfold admissible at ok;omega)) (p/2) 1 u := by
  apply actionFromCentre N p ok _ (smallPositive N p ok b)
  have w := smallCentre N p ok b
  split at w <;> omega

#print axioms smallCentre
#print axioms smallInterior
#print axioms smallAction
end OPAC.Tail
