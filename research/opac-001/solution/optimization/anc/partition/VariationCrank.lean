import VariationCorrection

/-! Explicit ordinary crank split in midpoint coordinates.
The modified quotient and its required inequalities are parameters. -/
namespace OPAC.Variation.Perm
open OPAC.Fibre OPAC.Port
noncomputable section
open Classical
variable {X : Type} {A : World X} {n h k : Nat}

def residual (Q H T : Int → Int) (i : Int) := Q i+H i-(T (i+1)-T i+T (i-1))

theorem residualSupply (big : 2≤h) (Q H : Int → Int)
    (f : finite Q) (g : finite H) (sy : ∀ i, Q (-i)=Q i)
    (z : ∀ i,H (-i)=H i) (R : Int) (u : 0≤R) (r : Bool)
    (m : ∀ i,A.n i=expand h 1 Q i+expand h 1 H i)
    (pos : ∀ i,0≤residual Q H (tips R r) i)
    (lo : tips R r 0≤A.s) (cap : A.s≤residual Q H (tips R r) 0+tips R r 0) :
    Coefficients A h (if R=0 then 1 else if r then 3 else 2) := by
  apply supply big (residual Q H (tips R r)) _ pos _ R u r _ lo cap
  · obtain ⟨a,b⟩ := f
    obtain ⟨c,d⟩ := g
    refine ⟨a+c+R.toNat+2,?_⟩
    intro i w
    rw [residual,b i (by omega),d i (by omega)]
    have t (j : Int) (v : i-1≤j) (l : j≤i+1) : tips R r j=0 := by
      unfold tips
      split <;> grind
    rw [t (i+1) (by omega) (by omega),t i (by omega) (by omega),t (i-1) (by omega) (by omega)]
    rfl
  · intro i
    rw [residual,residual,sy,z,show -i+1= -(i-1) by omega,show -i-1= -(i+1) by omega,
      tipsSym,tipsSym,tipsSym]
    omega
  · funext i
    have e : combine (residual Q H (tips R r)) (tips R r)=fun j => Q j+H j := by
      funext j;unfold combine residual;omega
    rw [e,m]
    exact (Fibre.totalAdd _ _ _).symm

def delta (j i : Int) := ind (i=j)

theorem adjacent (h : Nat) (j m : Int) :
    expand h 1 (delta (j+1)) m-expand h 1 (delta j) m=
    ind (j+h+1=m)-ind (j-h=m) := by
  have e : expand h 1 (delta (j+1)) m=expand h 1 (delta j) (m-1) := by
    apply byTerms
    intro i _
    unfold delta
    apply congrArg ind
    apply propext
    omega
  rw [e]
  have v := difference h 1 (delta j) m
  have a : delta j (m+h*1)=ind (j-h=m) := by
    apply congrArg ind;apply propext;omega
  have b : delta j (m+h*1-Fibre.width h 1)=ind (j+h+1=m) := by
    apply congrArg ind;apply propext;unfold Fibre.width;omega
  rw [a,b] at v
  omega

def crankH (R j : Int) := (delta (R+1) j-delta R j)+(delta (-R-1) j-delta (-R) j)

theorem crankExpand (h : Nat) (R m : Int) :
    expand h 1 (crankH R) m=restoreTerm (R+h+1) (R+h+1-modulus h) m := by
  have a := adjacent h R m
  have b := adjacent h (-R-1) m
  rw [show -R-1+1= -R by omega] at b
  have e : expand h 1 (crankH R) m =
      (expand h 1 (delta (R+1)) m-expand h 1 (delta R) m)+
      (expand h 1 (delta (-R-1)) m-expand h 1 (delta (-R)) m) := by
    unfold expand crankH
    rw [totalAdd,totalSub,totalSub]
  rw [e,a,restoreTerm,show R+h+1-modulus h=R-h by unfold modulus period;omega,
    show -(R+h+1)= -R-1-h by omega,show -(R-h)= -R-1+h+1 by omega]
  omega

theorem crankCoefficients (v : 2≤n) (pos : 1≤k)
    (prog : (h=2 ∧ n=5*k+4) ∨ (h=3 ∧ n=7*k+5) ∨ (h=5 ∧ n=11*k+6))
    (C : Int → Int) (f : finite C) (e : (Crank.adjusted v (period h)).n=expand h 1 C)
    (nn : ∀ i, 0≤C i) (endpt : 1≤C ((n:Int)-h-2)) (near : k=1 → 1≤C 1)
    (cap : (Tail.s n:Int)≤C 0+(if k=1 then 2 else 0)) :
    Coefficients (Crank.ordinary v) h (crankE k) := by
  let R := (n:Int)-h-1
  let r := decide (k=1)
  have large : 5≤R := by unfold R;omega
  have sy := centerSymm _ _ _ (by decide) f e
  have eq : crankE k=(if R=0 then (1:Int) else if r then 3 else 2) := by
    simp [crankE,r,show R≠0 by omega]
  have mid : residual C (crankH R) (tips R r) 0=C 0+(if r then 1 else 0) := by
    unfold residual crankH delta tips ind
    split <;> grind
  rw [eq]
  refine residualSupply (by omega) C (crankH R) f ?_ sy ?_ R (by omega) r ?_ ?_ ?_ ?_
  · refine ⟨R.toNat+2,?_⟩
    intro i w
    unfold crankH delta ind
    split <;> split <;> split <;> split <;> omega
  · intro i
    have a (j : Int) : delta j (-i)=delta (-j) i := by
      apply congrArg ind;apply propext;omega
    simp only [crankH,a]
    rw [show -(R+1)= -R-1 by omega,show -(-R-1)=R+1 by omega,Int.neg_neg,Int.add_comm]
  · intro i
    rw [crankRestore,e,crankExpand,show R+h+1=(n:Int) by unfold R;omega]
  · intro i
    have u := nn i
    have a : i=R-1 ∨ i= -(R-1) → 1≤C i := by
      rw [show R-1=(n:Int)-h-2 by unfold R;omega]
      rintro (rfl|rfl)
      · exact endpt
      · rw [sy];exact endpt
    have b : r=true → i=1 ∨ i= -1 → 1≤C i := by
      intro z
      rintro (rfl|rfl)
      · exact near (of_decide_eq_true z)
      · rw [sy];exact near (of_decide_eq_true z)
    unfold residual crankH delta tips ind
    grind
  · rw [Crank.fixedCount]
    unfold tips
    split
    · have p : n=9 ∨ n=12 ∨ n=17 := by unfold r at *;simp_all;omega
      rcases p with rfl|rfl|rfl <;> decide +kernel
    · omega
  · rw [Crank.fixedCount,mid]
    simp [tips,r,show 0≠R by omega]
    split <;> split at cap <;> omega

#print axioms restored
#print axioms residualSupply
#print axioms crankCoefficients
end
end OPAC.Variation.Perm
