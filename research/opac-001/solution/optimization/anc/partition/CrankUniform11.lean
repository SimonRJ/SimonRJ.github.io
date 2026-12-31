import CrankUniform
import CrankRoots11

/-!
Transfer a vanishing first difference of the Winquist product to the
uniformity of literal crank classes modulo eleven. This module makes
the input support statement explicit.
-/
namespace OPAC.Crank
open Fibre Port
noncomputable section
namespace Op

def W11 (k : Nat) (f : S) :=
  E 0 k (E 0 k (E 5 k (E (-5) k (E 2 k (E (-2) k (E (-4) k (E 4 k (E 3 k (E (-3) k f)))))))))

def Support11 := ∀ (k : Nat) (n : Int), n≤k → n%11=6 →
    ∀ i, W11 k (root 11) n i=W11 k (root 11) n (i-1)

theorem rearrange11 (k : Nat) (f : S) :
    E 5 k (E (-5) k (E 4 k (E (-4) k (E 3 k (E (-3) k (E 0 k (E 2 k (E (-2) k (E 0 k f))))))))) =
    W11 k f := by
  rw [swapE (-3) 0,swapE 3 0,swapE (-4) 0,swapE 4 0,swapE (-5) 0,swapE 5 0,
    swapE (-2) 0,swapE 2 0,swapE (-3) 0,swapE 3 0,swapE (-4) 0,swapE 4 0,swapE (-5) 0,swapE 5 0,
    swapE (-3) 2,swapE 3 2,swapE (-4) 2,swapE 4 2,
    swapE (-3) (-2),swapE 3 (-2),swapE (-4) (-2),swapE 4 (-2),swapE 4 (-4)]
  rfl

theorem eleven (support : Support11) (k : Nat) (r : (k:Int)%11=6) (i : Int) :
    C 11 k k i=C 11 k k (i-1) := by
  have a : ∀ n : Int, n≤k → n%11=6 → ∀ j, atom 1 0 (prod11 k (C 11 k)) n j=0 := by
    intro n l m j
    have g := (((((((((generating 11 k).prod (-2) k).prod 2 k).prod 0 k).prod (-3) k).prod 3 k).prod
      (-4) k).prod 4 k).prod (-5) k).prod 5 k
    rw [atom,Int.sub_zero,prod11,prod7,prod5,g n l,g n l,rearrange11]
    exact Int.sub_eq_zero.mpr (support k n l m j)
  have t := clear11 k _ (Clow 11 k) (Cper 11 k) a k (by omega) r i
  rwa [atom,Int.sub_zero,Int.sub_eq_zero] at t

end Op
def count11 (n : Nat) (i : Int) :=
    num (Tail.partEnum n) (fun x => crank x.val%11=i%11)

theorem elevenDifference (support : Op.Support11) (n : Nat) (h : n%11=6) (i : Int) :
    count11 n i=count11 n (i-1) := by
  rw [count11,count11,←Op.literalAt _ _ (by omega),←Op.literalAt _ _ (by omega)]
  exact Op.eleven support n (by omega) i

theorem countTotal11 (n : Nat) :
    total (List.range 11) (fun i => count11 n i)=(parts n).length := by
  unfold count11 num
  rw [totalSwap]
  have g (x : Part n) :
      total (List.range 11) (fun i => ind (crank x.val%11=(i:Int)%11))=1 := by
    let j := (crank x.val%11).toNat
    have b : j<11 := by unfold j;omega
    rw [onePoint List.nodup_range (List.mem_range.mpr b) _ (by
      intro i hi ne;rw [List.mem_range] at hi;apply no;unfold j at ne;omega)]
    apply yes;unfold j;omega
  simp only [g,totalConst,Int.mul_one,Tail.partEnum,List.length_attachWith]

theorem countTimes11 (support : Op.Support11) (n : Nat) (h : n%11=6) (i : Int) :
    11*count11 n i=(parts n).length := by
  have same (j : Nat) : count11 n j=count11 n 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [elevenDifference support n h,Int.natCast_succ,Int.add_sub_cancel,ih]
  have t := countTotal11 n
  simp only [same,totalConst,List.length_range] at t
  have v : count11 n i=count11 n (i%11).toNat := by
    unfold count11
    apply byTerms
    intro x _
    apply congrArg ind
    apply propext
    omega
  rw [v,same]
  exact t

theorem crankUniform11 (support : Op.Support11) (n : Nat) (h : n%11=6) (i : Int) :
    num (Tail.partEnum n) (fun x => crank x.val%11=i%11)=↑((parts n).length / 11 : Nat) := by
  have t := countTimes11 support n h i
  change count11 n i=_
  omega

theorem partitionDiv11 (support : Op.Support11) (n : Nat) (h : n%11=6) :
    (parts n).length%11=0 := by
  have := countTimes11 support n h 0
  omega

#print axioms crankUniform11
#print axioms partitionDiv11
end
end OPAC.Crank
