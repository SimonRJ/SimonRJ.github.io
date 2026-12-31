import CrankSupport

namespace OPAC.Crank.Op

theorem zeroEleven {f : S} (z : Int) (a : Nat) (ha : (z*a-1)%11=0)
    (n : Int) (hp : periodic 11 f) (h : ∀ i, atom z 0 f n i=0) :
    ∀ i, f n i=f n (i-1) := by
  have eq (j : Int) : f n (j-z)=f n j := by
    have := h j
    simp only [atom,Int.sub_zero] at this;omega
  intro i
  exact (repeatPeriod eq i a).symm.trans (congrRow (hp n) _ _ (by omega))

theorem diffZeroEleven {f : S} (z n : Int) (hp : periodic 11 f)
    (d : ∀ i, atom z 0 f n i=atom z 0 f n (i-1)) : ∀ j, atom z 0 f n j=0 := by
  intro j
  have c (i : Int) : f n i-f n (i-z)=atom z 0 f n j := by
    have t := congrRow (g:=atom z 0 f n) (p:=1) (fun k => (d k).symm) i j (by simp)
    simpa only [atom,Int.sub_zero] using t
  have count (k : Nat) : f n j-f n (j-z*k)=k*atom z 0 f n j := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := c (j-z*k)
      rw [Int.natCast_succ,Int.mul_add,Int.mul_one,Int.add_mul,Int.one_mul,
        show j-(z*k+z)=j-z*k-z by omega]
      omega
  have t := count 11
  rw [congrRow (hp n) (j-z*((11:Nat):Int)) j (by omega)] at t
  omega

theorem zeroWinquist (f : S) (n : Int) (hp : periodic 11 f)
    (h : ∀ i, atom 5 0 (atom 2 0 (atom (-4) 0 (atom 3 0 f))) n i=0) (i : Int) :
    f n i=f n (i-1) := by
  have p := periodicAtom 11 3 0 hp
  have q := periodicAtom 11 (-4) 0 p
  have u := periodicAtom 11 2 0 q
  have d := zeroEleven 5 9 (by decide) n u h
  have e := zeroEleven 2 6 (by decide) n q (diffZeroEleven _ n q d)
  have a := zeroEleven (-4) 8 (by decide) n p (diffZeroEleven _ n p e)
  exact zeroEleven 3 4 (by decide) n hp (diffZeroEleven _ n hp a) i
#print axioms zeroWinquist
end OPAC.Crank.Op
