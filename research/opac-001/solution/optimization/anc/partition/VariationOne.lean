import VariationSingle

/-! Corollary on a single exceptional orbit of full diameter. -/
namespace OPAC.Variation.Perm
open OPAC.Fibre OPAC.Port
noncomputable section
open Classical
variable {n h k : Nat}

theorem positiveSelf (hi : 4≤n) : 1≤Tail.s n := by
  let j := (n-1)/2
  have mem : ∃ x, x∈Tail.self n := by
    by_cases d : n=2*j+1
    · have t := (Tail.hookLegal (b:=j) (n:=0) (y:=[]) (by
        apply Tail.memBand.mpr;exact ⟨trivial,rfl,rfl,Nat.zero_le _⟩)).1
      rw [Nat.zero_add,←d] at t
      exact ⟨_,(List.mem_filter.mp t).1⟩
    · have t := (Tail.hookLegal (b:=j) (n:=1) (y:=[1]) (by
        apply Tail.memBand.mpr
        exact ⟨by decide,rfl,rfl,show 1≤j by unfold j;omega⟩)).1
      rw [show 1+(2*j+1)=n by unfold j at *;omega] at t
      exact ⟨_,(List.mem_filter.mp t).1⟩
  obtain ⟨x,m⟩ := mem
  exact List.length_pos_of_mem m

def ray (p R i : Int) := if 0<i ∧ i≤R ∧ i%p=0 then (1:Int) else 0

def partQ (p R i : Int) := ray p R i-ray p R (i+1)

def oneQ (p R i : Int) := delta 0 i+(partQ p R i+partQ p R (-i))

theorem rayEdge {p R : Int} (hp : p=5 ∨ p=7) (u : 0≤R) (r : R%p=0) (i : Int) :
    ray p R i-ray p R (i-p)=ind (p=i)-ind (R+p=i) := by
  unfold ray ind
  rcases hp with rfl|rfl <;> split <;> split <;> split <;> split <;> omega

theorem rayExpand {R : Int} (hp : h=2 ∨ h=3) (u : 0≤R) (r : R%modulus h=0) (m : Int) :
    expand h 1 (partQ (modulus h) R) m=ind (R+h=m)-ind ((h:Int)=m) := by
  let P := ray (modulus h) R
  have e : expand h 1 (partQ (modulus h) R) m=expand h 1 P m-expand h 1 P (m+1) := by
    unfold expand partQ
    rw [totalSub]
    have a (i : Nat) : m-shift h 1 i+1=m+1-shift h 1 i := by omega
    simp only [a,P]
  have g := difference h 1 P (m+1)
  rw [show m+1-1=m by omega,Int.mul_one,show Fibre.width h 1=modulus h by
    unfold Fibre.width modulus period;omega] at g
  have t := rayEdge (p:=modulus h) (by unfold modulus period;omega) u r (m+1+h)
  have a : ind (modulus h=m+1+h)=ind ((h:Int)=m) := by
    apply congrArg ind;apply propext;unfold modulus period;omega
  have b : ind (R+modulus h=m+1+h)=ind (R+h=m) := by
    apply congrArg ind;apply propext;unfold modulus period;omega
  rw [a,b] at t
  unfold P at g
  rw [e];unfold P;omega

theorem oneExpand {R : Int} (hp : h=2 ∨ h=3) (u : 0≤R) (r : R%modulus h=0) (m : Int) :
    expand h 1 (oneQ (modulus h) R) m=
      expand h 1 (delta 0) m+restoreTerm (R+h) h m := by
  have e : expand h 1 (oneQ (modulus h) R) m=
      expand h 1 (delta 0) m+(expand h 1 (partQ (modulus h) R) m+
      expand h 1 (fun i => partQ (modulus h) R (-i)) m) := by
    unfold expand oneQ;rw [totalAdd,totalAdd]
  rw [e,reflectExpand,rayExpand hp u r,rayExpand hp u r,restoreTerm]
  have w (i : Int) : ind (i= -m)=ind (-i=m) := by apply congrArg ind;apply propext;omega
  rw [w,w]

theorem oneUpper {p R : Int} (hp : p=5 ∨ p=7) (u : 0≤R) (i : Int) :
    oneQ p R i≤rail p R i := by
  have t (x : Int) : 0≤ray p R x := by unfold ray;split <;> omega
  have a := t (i+1)
  have b := t (-i+1)
  have e : delta 0 i+(ray p R i+ray p R (-i))=rail p R i := by
    unfold ray delta ind rail
    rcases hp with rfl|rfl <;> split <;> split <;> split <;> split <;> omega
  unfold oneQ partQ
  omega

theorem oneInput (prog : (h=2 ∧ n=5*k+4) ∨ (h=3 ∧ n=7*k+5))
    (hyp : 39≤n → Tail.RankDecreasing n) :
    let R := (n:Int)-h-2
    SingleInput (Crank.rankWorld n) h 1 R
      (fun i => Tail.centred n (period h) i-oneQ (modulus h) R i) := by
  intro R
  have hp : period h=5 ∨ period h=7 := by unfold period;omega
  have hp' : modulus h=5 ∨ modulus h=7 := by unfold modulus;omega
  have ok : Tail.admissible n (period h) := by unfold Tail.admissible period;omega
  have hi : 4≤n := by omega
  let C := Tail.centred n (period h)
  have u : 0≤R := by unfold R;omega
  have rr : R%modulus h=0 := by
    unfold R modulus period
    rcases prog with ⟨rfl,q⟩|⟨rfl,q⟩ <;> omega
  have sy : ∀ i,C (-i)=C i := Tail.symmetry n _ ok hi
  have z : C R=1 := by
    unfold C Tail.centred
    rw [show R-(↑(period h/2):Int)=(n:Int)-1-period h by unfold R period;omega]
    exact Tail.endValue n _ hp hi
  obtain ⟨nn,cap⟩ := Tail.coefficients n _ ok hyp
  constructor
  · obtain ⟨N,t⟩ := Tail.centredFinite n _ ok hi
    refine ⟨N+R.toNat+2,?_⟩
    intro i b
    have w (j : Int) (x : j<0 ∨ R<j) : ray (modulus h) R j=0 := by
      unfold ray;split <;> omega
    dsimp only
    rw [t i (by omega),oneQ,partQ,partQ,w _ (by omega),w _ (by omega),w _ (by omega),
      w _ (by omega),delta,no (show i≠0 by omega)]
    rfl
  · intro i
    have a := oneUpper hp' u i
    change 0≤C i-oneQ _ _ i
    unfold rail at a
    split at a
    · rename_i d
      by_cases q : i=R ∨ i= -R
      · have e : C i=1 := by rcases q with rfl|rfl;exact z;rw [sy,z]
        omega
      · let j := i-(↑(period h/2):Int)
        have w : 2-(n:Int)+period h≤j ∧ j≤(n:Int)-1-2*period h ∧
            j%period h=((n:Int)-1)%period h := by
          unfold j;unfold R at q d;unfold modulus at d
          rcases prog with ⟨rfl,v⟩|⟨rfl,v⟩ <;> unfold period at * <;> omega
        have y : 2≤C i := Tail.interiorAll n _ ok hyp j w.1 w.2.1 w.2.2
        omega
    · have t : 0≤C i := nn i
      omega
  · intro i
    have d : delta 0 (-i)=delta 0 i := by simp [delta]
    rw [Tail.symmetry n _ ok hi,oneQ,oneQ,d,Int.neg_neg,Int.add_comm (partQ _ _ (-i))]
  · intro m
    have w : expand h 1 (fun i => C i-oneQ (modulus h) R i) m=
        expand h 1 C m-expand h 1 (oneQ (modulus h) R) m := totalSub _ _ _
    rw [rankRestore hi,Tail.worldExpansion _ _ hi hp,show period h/2=h by unfold period;omega,
      w,oneExpand (by omega) u rr,shellExpansion (by omega),Int.mul_one,Int.mul_one,
      show R+h=(n:Int)-2 by unfold R;omega,
      show (h:Int)+1+R=(n:Int)-1 by unfold R;omega]
    unfold C restoreTerm
    omega
  · rw [Crank.rankFixed];have := positiveSelf hi;omega
  · rw [Crank.rankFixed]
    have := oneUpper hp' u 0
    unfold rail at this
    split at this <;> omega

theorem oneExists (prog : (h=2 ∧ n=5*k+4) ∨ (h=3 ∧ n=7*k+5))
    (hyp : 39≤n → Tail.RankDecreasing n) :
    ∃ (F : Bij (Part n) (Part n)) (l : Laws (Crank.rankWorld n) h F), Exceptions l=1 := by
  obtain ⟨Y,B,⟨d⟩⟩ := singleAllocate (by omega) (oneInput prog hyp)
  have rr : ((n:Int)-h-2)%modulus h=0 := by
    unfold modulus period;rcases prog with ⟨rfl,q⟩|⟨rfl,q⟩ <;> omega
  exact ⟨_,singleLaw (by omega) rr d,oneDefect _ (by omega) rr d⟩

#print axioms positiveSelf
#print axioms oneInput
#print axioms oneExists
end
end OPAC.Variation.Perm
