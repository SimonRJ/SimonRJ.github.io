import VariationCrank
import TailComplete

/-! Restore the ordinary rank by a second difference of a finite
arithmetic progression. Endpoint and central repairs are simultaneous. -/
namespace OPAC.Variation.Perm
open OPAC.Fibre OPAC.Port
noncomputable section
open Classical
variable {n h k : Nat}

def rail (p R i : Int) := if -R≤i ∧ i≤R ∧ i%p=0 then (1:Int) else 0
def rankH (p R i : Int) := (rail p R (i+1)-rail p R i)-(rail p R i-rail p R (i-1))

theorem railEdge {p R : Int} (hp : p=5 ∨ p=7) (u : 0≤R) (r : R%p=0) (i : Int) :
    rail p R i-rail p R (i-p)=ind (-R=i)-ind (R+p=i) := by
  unfold rail ind
  rcases hp with rfl|rfl <;> split <;> split <;> split <;> split <;> omega

theorem railExpand {R : Int} (prog : h=2 ∨ h=3)
    (u : 0≤R) (r : R%modulus h=0) (m : Int) :
    expand h 1 (rankH (modulus h) R) m=restoreTerm (R+h+1) (R+h) m := by
  let P := rail (modulus h) R
  have e : expand h 1 (rankH (modulus h) R) m=
      (expand h 1 P (m+1)-expand h 1 P m)-(expand h 1 P m-expand h 1 P (m-1)) := by
    unfold expand rankH
    rw [totalSub,totalSub,totalSub]
    have a (i : Nat) : m-shift h 1 i+1=m+1-shift h 1 i := by omega
    have b (i : Nat) : m-shift h 1 i-1=m-1-shift h 1 i := by omega
    simp only [a,b,P]
  have d (i : Int) : expand h 1 P i-expand h 1 P (i-1)=
      ind (-R=i+h)-ind (R+modulus h=i+h) := by
    rw [difference,Int.mul_one,show Fibre.width h 1=modulus h by
      unfold Fibre.width modulus period;omega]
    exact railEdge (by unfold modulus period;omega) u r _
  rw [e]
  have a := d (m+1)
  rw [show m+1-1=m by omega] at a
  have b := d m
  have c (i : Int) : ind (-R=i+h)=ind (-(R+h)=i) := by
    apply congrArg ind;apply propext;omega
  have f (i : Int) : ind (R+modulus h=i+h)=ind (R+h+1=i) := by
    apply congrArg ind;apply propext;unfold modulus period;omega
  rw [c,f] at a b
  have w : ind (-(R+h)=m+1)=ind (-(R+h+1)=m) := by
    apply congrArg ind;apply propext;omega
  have z : ind (R+h+1=m+1)=ind (R+h=m) := by
    apply congrArg ind;apply propext;omega
  rw [w,z] at a
  unfold restoreTerm
  omega

theorem rankPositive {p R : Int} (hp : p=5 ∨ p=7) (u : 0≤R) (r : R%p=0)
    (C : Int → Int) (nn : ∀ i,0≤C i) (endpt : C R=1) (sy : ∀ i,C (-i)=C i)
    (int : ∀ i,-R<i → i<R → i%p=0 → 2≤C i) (b : Bool) (i : Int) :
    0≤residual C (rankH p R) (tips R b) i := by
  have sub (j : Int) : tips R b j≤rail p R j := by
    unfold tips rail
    cases b <;> rcases hp with rfl|rfl <;> simp only [Bool.false_eq_true,true_and,false_and,or_false] <;>
      split <;> split <;> omega
  have left := sub (i-1)
  have right := sub (i+1)
  have here : 2*rail p R i ≤ C i+tips R b i := by
    by_cases q : i=R ∨ i= -R
    · have a : C i=1 := by rcases q with rfl|rfl;exact endpt;rw [sy,endpt]
      have w : tips R b i=1 := by unfold tips;split <;> grind
      rw [w,a]
      unfold rail;split <;> omega
    · have z : 0≤tips R b i := by unfold tips;split <;> omega
      unfold rail
      split
      · rename_i x
        have := int i (by omega) (by omega) x.2.2
        omega
      · have := nn i;omega
  unfold residual rankH
  omega

theorem rankCentresSmall (n p : Nat) (ok : Tail.admissible n p) (z : n≤2*p+p/2+2) :
    1≤Tail.s n := by
  have t : n=4 ∨ n=5 ∨ n=9 ∨ n=12 ∨ n=14 ∨ n=19 := by unfold Tail.admissible at ok;omega
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem rankCoefficients (prog : (h=2 ∧ n=5*k+4) ∨ (h=3 ∧ n=7*k+5))
    (hyp : 39≤n → Tail.RankDecreasing n) : Coefficients (Crank.rankWorld n) h (rankE (modulus h) n) := by
  have hp : period h=5 ∨ period h=7 := by unfold period;omega
  have hp' : modulus h=5 ∨ modulus h=7 := by unfold modulus;omega
  have ok : Tail.admissible n (period h) := by unfold Tail.admissible period;omega
  have hi : 4≤n := by omega
  let R := (n:Int)-h-2
  let C := Tail.centred n (period h)
  let r := decide (n≤2*period h+period h/2+2)
  have u : 0≤R := by unfold R;omega
  have rr : R%modulus h=0 := by
    unfold R modulus period
    rcases prog with ⟨rfl,q⟩|⟨rfl,q⟩ <;> omega
  have eq : rankE (modulus h) n=(if R=0 then (1:Int) else if r then 3 else 2) := by
    unfold rankE modulus R r period
    simp only [decide_eq_true_eq]
    split <;> repeat' first | split | omega
  have sy : ∀ i,C (-i)=C i := Tail.symmetry n _ ok hi
  have z : C R=1 := by
    unfold C Tail.centred
    rw [show R-(↑(period h/2):Int)=(n:Int)-1-period h by unfold R period;omega]
    exact Tail.endValue n _ hp hi
  have nn := (Tail.coefficients n _ ok hyp).1
  have int (i : Int) (a : -R<i) (b : i<R) (d : i%modulus h=0) : 2≤C i := by
    let j := i-(↑(period h/2):Int)
    have w : 2-(n:Int)+period h≤j ∧ j≤(n:Int)-1-2*period h ∧
        j%period h=((n:Int)-1)%period h := by
      unfold j;unfold R at a b;unfold modulus at d
      rcases prog with ⟨rfl,q⟩|⟨rfl,q⟩ <;> unfold period at * <;> omega
    exact Tail.interiorAll n _ ok hyp j w.1 w.2.1 w.2.2
  have cap : (Tail.s n:Int)≤C 0-(if r then 0 else 2) := by
    have a := Tail.centralEstimate n _ ok hyp
    unfold C r
    simp only [decide_eq_true_eq]
    split <;> split at a <;> omega
  rw [eq]
  refine residualSupply (by omega) C (rankH (modulus h) R) (Tail.centredFinite n _ ok hi)
    ?_ sy ?_ R u r ?_ (rankPositive hp' u rr C nn z sy int r) ?_ ?_
  · refine ⟨R.toNat+2,?_⟩
    intro i w
    have t (j : Int) (a : i-1≤j) (b : j≤i+1) : rail (modulus h) R j=0 := by
      unfold rail;split <;> omega
    rw [rankH,t (i+1) (by omega) (by omega),t i (by omega) (by omega),t (i-1) (by omega) (by omega)]
    rfl
  · intro i
    have s (j : Int) : rail (modulus h) R (-j)=rail (modulus h) R j := by
      unfold rail
      rcases hp' with e|e <;> rw [e] <;> split <;> split <;> omega
    rw [rankH,rankH,show -i+1= -(i-1) by omega,show -i-1= -(i+1) by omega,s,s,s]
    omega
  · intro m
    rw [rankRestore hi,Tail.worldExpansion _ _ hi hp,railExpand (by omega) u rr,
        show R+h+1=(n:Int)-1 by unfold R;omega,show R+h=(n:Int)-2 by unfold R;omega]
    rw [show period h/2=h by unfold period;omega]
  · rw [Crank.rankFixed]
    unfold tips
    split
    · rename_i q
      have : n≤2*period h+period h/2+2 := by
        unfold r at q;unfold R at q;simp only [decide_eq_true_eq] at q;unfold period at *;omega
      have := rankCentresSmall n _ ok this
      omega
    · omega
  · rw [Crank.rankFixed]
    have a : R=0 ∨ 5≤R := by unfold R;omega
    have g : rail (modulus h) R 0=1 := by simp [rail,u]
    have w (i : Int) (x : i=1 ∨ i= -1) : rail (modulus h) R i=0 ∧ tips R r i=0 := by
      unfold rail tips
      rcases hp' with e|e <;> rw [e] <;> split <;> split <;> grind
    have t := w (0+1) (by omega)
    have j := w (0-1) (by omega)
    rw [residual,rankH,t.1,g,j.1,t.2,j.2]
    unfold tips
    split <;> split at cap <;> grind

#print axioms railExpand
#print axioms rankPositive
#print axioms rankCoefficients

theorem rankOptimal (prog : (h=2 ∧ n=5*k+4) ∨ (h=3 ∧ n=7*k+5))
    (hyp : 39≤n → Tail.RankDecreasing n) :
    ∃ (F : Bij (Part n) (Part n)) (l : Laws (Crank.rankWorld n) h F),
      Attains l (rankE (modulus h) n) :=
  rankAttain prog (rankCoefficients prog hyp)

#print axioms rankOptimal
end
end OPAC.Variation.Perm
