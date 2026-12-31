import CrankRoots
import CrankSeries
import CrankSupport
import CrankAction
/-!
Uniformity of ordinary crank residues via finite coefficient operators.
No analytic convergence, division of polynomials, or nonnegativity
theorem is needed.
-/
namespace OPAC.Crank
open Fibre Port
noncomputable section
namespace Op

theorem rootOff (p : Int) : ∀ n : Int, n≠0 → ∀ i, root p n i=0 := by
  intro n h i;rw [root,ite_eq_right h]
theorem rootLow (p : Int) : low (root p) := fun n h => rootOff p n (by omega)
theorem rootPer (p : Int) : periodic p (root p) := by
  intro n i;unfold root base;rw [Int.sub_emod];simp

theorem Cper (p : Int) (k : Nat) : periodic p (C p k) :=
  periodicAtom _ _ _ (Bperiod _ _ _ _)
theorem Clow (p : Int) (k : Nat) : low (C p k) :=
  lowAtom _ _ (by decide) (Blow _ _ _ (by decide) _)

theorem five (k : Nat) (r : (k:Int)%5=4) (i : Int) :
    C 5 k k i=C 5 k k (i-1) := by
  have a : ∀ n : Int, n≤k → n%5=4 → ∀ j, atom 1 0 (prod5 k (C 5 k)) n j=0 := by
    intro n l m j
    have g := (((generating 5 k).prod (-2) k).prod 2 k).prod 0 k
    rw [atom,Int.sub_zero,prod5,g n l,g n l]
    exact Int.sub_eq_zero.mpr (support5 k _ (rootLow 5) (rootPer 5) (rootOff 5) n l m j)
  have t := clear5 k _ (Clow 5 k) (Cper 5 k) a k (by omega) r i
  rwa [atom,Int.sub_zero,Int.sub_eq_zero] at t

theorem seven (k : Nat) (r : (k:Int)%7=5) (i : Int) :
    C 7 k k i=C 7 k k (i-1) := by
  have a : ∀ n : Int, n≤k → n%7=5 → ∀ j, atom 1 0 (prod7 k (C 7 k)) n j=0 := by
    intro n l m j
    have g := (((((generating 7 k).prod (-2) k).prod 2 k).prod 0 k).prod (-3) k).prod 3 k
    rw [atom,Int.sub_zero,prod7,prod5,g n l,g n l]
    rw [swapE (-3) 0,swapE (-3) 2,swapE (-3) (-2),swapE (-3) 0,
      swapE 3 0,swapE 3 2,swapE 3 (-2),swapE 3 0]
    exact Int.sub_eq_zero.mpr (support7 k _ (rootLow 7) (rootPer 7) (rootOff 7) n l m j)
  have t := clear7 k _ (Clow 7 k) (Cper 7 k) a k (by omega) r i
  rwa [atom,Int.sub_zero,Int.sub_eq_zero] at t

end Op
variable {s : Bool} {n : Nat}

theorem crankDifference (h : good s n) (i : Int) :
    dist (n:=n) s (fun x => crank x.val) i=dist (n:=n) s (fun x => crank x.val) (i-1) := by
  have t := enough h
  rw [←Op.literal _ _ (by omega),←Op.literal _ _ (by omega)]
  cases s with
  | false => exact Op.five n h i
  | true => exact Op.seven n h i

theorem distTotal (s : Bool) (w : Part n → Int) :
    total (List.range (modN s)) (fun i => dist s w i)=(parts n).length := by
  unfold dist num
  rw [totalSwap]
  have g (x : Part n) :
      total (List.range (modN s)) (fun i => ind (w x%modN s=(i:Int)%modN s))=1 := by
    let j := (w x%modN s).toNat
    have b : j<modN s := by cases s <;> simp [j,modN] <;> omega
    rw [onePoint List.nodup_range (List.mem_range.mpr b) _ (by
      intro i hi ne;rw [List.mem_range] at hi;apply no
      cases s <;> simp [j,modN] at * <;> omega)]
    apply yes;cases s <;> simp [j,modN] <;> omega
  simp only [g,totalConst,Int.mul_one,Tail.partEnum,List.length_attachWith]

theorem crankUniform (h : good s n) : uniform s n := by
  let w : Part n → Int := fun x => crank x.val
  have same (j : Nat) : dist s w j=dist s w 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [show dist s w (j+1:Nat)=dist s w (↑(j+1:Nat)-1) from crankDifference h _,Int.natCast_succ,
        Int.add_sub_cancel,ih]
  have t := distTotal s w
  simp only [same,totalConst,List.length_range,Dihedral.partitionCount s n h,Int.natCast_mul] at t
  have z : dist s w 0=mean s n := by
    rw [meanSeeds h]
    cases s <;> simp [modN] at t <;> omega
  intro i
  rw [←z,←same (i%modN s).toNat]
  apply byTerms
  intro x _
  change ind (w x%modN s=i%modN s)=_
  apply congrArg ind
  apply propext
  cases s <;> simp [modN] <;> omega

theorem existence (h : good s n) (r k : Bool) : Nonempty (Intertwines h r k) :=
  (intertwiners h r k).mpr (crankUniform h)

def intertwiner (h : good s n) (r k : Bool) : Intertwines h r k :=
  (equivIso h r k).g (World.classify _ _ ((balancedEq _ _ _).mpr (by
    intro i;rw [Rdist,Kdist,crankUniform h i])) (sameFixed h r k))

#print axioms crankUniform
#print axioms existence
#print axioms intertwiner
end
end OPAC.Crank
