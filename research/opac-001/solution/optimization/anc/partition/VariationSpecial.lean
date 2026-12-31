import VariationInventory

/-! All ordinary rank and crank progressions. The finite deficits
are checked by kernel reduction on the actual partition lists. -/
namespace OPAC.Variation
open OPAC.Steps OPAC.Jumps
set_option maxRecDepth 150000
set_option maxHeartbeats 40000000

abbrev rankDeficit (p h : Int) (n : Nat) :=
  centre p h ((parts n).map rank)=(Tail.s n:Int)-2

abbrev crankDeficit (p h : Int) (n : Nat) :=
  centre p h ((parts n).map crank)=(Tail.s n:Int)-2

theorem rankSmall : rankDeficit 5 2 9 ∧ rankDeficit 5 2 14 ∧
    rankDeficit 7 3 12 ∧ rankDeficit 7 3 19 := by decide +kernel

theorem crankSmall : crankDeficit 5 2 9 ∧ crankDeficit 7 3 12 ∧
    crankDeficit 11 5 17 := by decide +kernel

def rankE (p : Int) (n : Nat) : Int :=
  if n=4 ∨ n=5 then 1 else
  if (p=5 ∧ (n=9 ∨ n=14)) ∨ (p=7 ∧ (n=12 ∨ n=19)) then 3 else 2

def crankE (k : Nat) : Int := if k=1 then 3 else 2

theorem rankOptima {p : Int} {n k : Nat}
    (prog : (p=5 ∧ n=5*k+4) ∨ (p=7 ∧ n=7*k+5))
    (os : List (Cycle p)) (b : (weights os).Perm ((parts n).map rank))
    (f : count os flag=(Tail.s n:Int)) :
    Optima p (rankE p n) ((parts n).map rank) os := by
  have hp : 5≤p := by omega
  apply profileBounds hp (h:=(p-1)/2) (by omega) (inventories (n:=n) (by omega)).1 b f
  unfold rankE
  split
  · exact .inl rfl
  · refine .inr ⟨by omega,?_⟩
    split
    · rename_i z
      refine .inr ⟨rfl,?_⟩
      obtain ⟨a,d,e,g⟩ := rankSmall
      rcases z with ⟨rfl,(rfl|rfl)⟩|⟨rfl,(rfl|rfl)⟩
      · exact Int.le_of_eq a
      · exact Int.le_of_eq d
      · exact Int.le_of_eq e
      · exact Int.le_of_eq g
    · exact .inl rfl

theorem crankOptima {p : Int} {n k : Nat} (pos : 1 ≤ k)
    (prog : (p=5 ∧ n=5*k+4) ∨ (p=7 ∧ n=7*k+5) ∨ (p=11 ∧ n=11*k+6))
    (os : List (Cycle p)) (b : (weights os).Perm ((parts n).map crank))
    (f : count os flag=(Tail.s n:Int)) :
    Optima p (crankE k) ((parts n).map crank) os := by
  have hp : 5≤p := by omega
  apply profileBounds hp (h:=(p-1)/2) (by omega) (inventories (n:=n) (by omega)).2 b f
  refine .inr ⟨by omega,?_⟩
  unfold crankE
  split
  · rename_i z
    refine .inr ⟨rfl,?_⟩
    obtain ⟨a,d,e⟩ := crankSmall
    subst k
    rcases prog with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Int.le_of_eq a
    · exact Int.le_of_eq d
    · exact Int.le_of_eq e
  · exact .inl rfl

def smallData (n : Nat) (p : Int) (xs : List Int) (w d v : Int) : Bool :=
  let ys := (parts n).map crank
  xs.length == p.toNat && decide (xs.Perm ys) &&
  (cyclic xs).all (fun x => x%p == 1) &&
  (xs.map fun x => (xs.map fun y => y-x).max?.getD 0).max? == some w &&
  ((cyclic xs).map fun x => (x.natAbs:Int)).max? == some d &&
  variation (cyclic xs) == v

theorem smallCrankWords :
    smallData 4 5 [0,-4,2,-2,4] 8 6 24 = true ∧
    smallData 5 7 [0,1,-5,3,-3,5,-1] 10 8 36 = true ∧
    smallData 6 11 [0,1,2,3,4,-6,6,-4,-3,-2,-1] 12 12 40 = true := by decide +kernel

theorem smallRankWords :
    ((parts 4).map rank).Perm (bent 5 (-3)) ∧
    ((parts 5).map rank).Perm (bent 7 (-4)) := by decide +kernel

#print axioms rankSmall
#print axioms crankSmall
#print axioms rankOptima
#print axioms crankOptima
#print axioms smallCrankWords
#print axioms smallRankWords
end OPAC.Variation
