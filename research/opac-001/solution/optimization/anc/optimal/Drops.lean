import Closure
/-! The number of downward jumps from each weight, and the test of a reflected action on the
first half of its seeds. -/
namespace OPAC.Variation.Perm
open OPAC.Fibre
noncomputable section
open Classical
variable {X : Type} {A : World X} {F : Bij X X} {h : Nat}

/-- Downward jumps from weight `m` when every increment is `b` or `b-bp`. -/
def fallsFrom (A : World X) (F : Bij X X) (h : Nat) (b m : Int) : Int :=
  num A.toEnum (fun x => A.wt x=m ∧ A.wt (F.f x)-A.wt x=b-width h b)

/-- The drop identity. In midpoint indices the coefficient at `m-bh` is the one written
`c_{m+b-bp}` in starting indices. No period, residue law or reflection is assumed. -/
theorem fallsQuotient {b : Int} (pb : 0<b) {C : Int → Int} (fin : finite C)
    (eq : A.n=expand h b C)
    (two : ∀ x, A.wt (F.f x)-A.wt x=b ∨ A.wt (F.f x)-A.wt x=b-width h b) (m : Int) :
    fallsFrom A F h b m=C (m-b*h) := by
  have wp : 0<width h b := widthPos h pb
  -- conservation at `m+b`
  have cons : ∀ m, A.n (m+b)=A.n m-fallsFrom A F h b m+fallsFrom A F h b (m+width h b) := by
    intro m
    change Fibre.total A.all (fun x => ind (A.wt x=m+b))=Fibre.total A.all (fun x => ind (A.wt x=m))-_+_
    rw [changeVar A.toEnum A.toEnum F]
    unfold fallsFrom num
    rw [←totalSub,←totalAdd]
    apply byTerms
    intro x _
    have := two x
    by_cases p : A.wt x=m <;> by_cases q : A.wt x=m+width h b <;>
      by_cases r : A.wt (F.f x)=m+b <;> by_cases s : A.wt (F.f x)-A.wt x=b-width h b <;>
      simp only [ind,p,q,r,s,ite_true,ite_false,and_true,and_self,true_and,false_and] <;>
      omega
  have falls : finite (fallsFrom A F h b) := by
    obtain ⟨N,g⟩ := bounded A
    refine ⟨N,fun i v => ?_⟩
    have a := g i v
    have lo : 0≤fallsFrom A F h b i := by
      have := totalLE A.all (f:=fun _ => 0)
        (g:=fun x => ind (A.wt x=i ∧ A.wt (F.f x)-A.wt x=b-width h b)) (fun x => by unfold ind;split <;> omega)
      rw [totalConst,Int.mul_zero] at this;exact this
    have hi : fallsFrom A F h b i≤A.n i := totalLE A.all (fun x => by
      unfold ind;split <;> split <;> simp_all)
    omega
  have shifted : finite (fun m => C (m-b*h)) := by
    obtain ⟨N,g⟩ := fin
    refine ⟨N+(b*h).natAbs,fun i v => g _ ?_⟩
    omega
  refine congrFun (diffUnique wp falls shifted ?_) m
  intro m
  have c := cons (m-width h b)
  have d := difference h b C (m-width h b+b)
  rw [←eq] at d
  rw [show m-width h b+b-b=m-width h b by omega,
    show m-width h b+width h b=m by omega] at *
  have w : width h b=2*(b*h)+b := by unfold width;grind
  rw [Int.mul_comm (h:Int) b] at d
  rw [show m-width h b+b+b*h-width h b=m-width h b-b*h-(width h b-(2*(b*h)+b))-(2*(b*h)+b)+2*(b*h)+b by omega] at d
  rw [w] at d ⊢
  rw [w] at c
  rw [show m-(2*(b*h)+b)+b+b*h=m-b*h by omega,
    show m-(2*(b*h)+b)-b*h-(2*(b*h)+b-(2*(b*h)+b))-(2*(b*h)+b)+2*(b*h)+b=m-(2*(b*h)+b)-b*h by omega] at d
  omega

/-- Drops among the first `k` steps from `x`. -/
def fallsAlong (A : World X) (F : Bij X X) (h : Nat) (x : X) : Nat → Int
  | 0 => 0
  | k+1 => fallsAlong A F h x k+
      ind (A.wt (F.f (Fibre.run F.f x k))-A.wt (Fibre.run F.f x k)=1-modulus h)
def step2 (A : World X) (F : Bij X X) (h : Nat) (x : X) :=
  A.wt (F.f x)-A.wt x=1 ∨ A.wt (F.f x)-A.wt x=1-modulus h

theorem alongSum (x : X) (k : Nat) (v : ∀ i, i<k → step2 A F h (Fibre.run F.f x i)) :
    A.wt (Fibre.run F.f x k)=A.wt x+k-modulus h*fallsAlong A F h x k ∧ 0≤fallsAlong A F h x k := by
  have p := room h
  induction k with
  | zero => simp [fallsAlong]
  | succ k ih =>
    obtain ⟨a,b⟩ := ih (fun i u => v i (by omega))
    have c := v k (by omega)
    rw [ranSucc,fallsAlong,Int.mul_add]
    unfold step2 at c
    rcases c with c|c
    · rw [no (by omega)];omega
    · rw [yes c];omega

/-- Allowed increments throughout are the same as spread at most `p-1`, that is, as orbits
on `p` consecutive weights. -/
theorem consecutiveSpread (l : Laws A h F) :
    (∀ x, step2 A F h x) ↔ Spread A F (modulus h-1) := by
  have p := room h
  have m : modulus h=2*(h:Int)+1 := by unfold modulus period;omega
  constructor
  · intro v x i
    have key : ∀ j, j<period h → A.wt (Fibre.run F.f x j)-A.wt x≤modulus h-1 := by
      intro j u
      obtain ⟨a,b⟩ := alongSum x j (fun i _ => v _)
      have := Int.mul_nonneg (Int.le_of_lt p) b
      unfold period at u
      omega
    have e : Fibre.run F.f x i=Fibre.run F.f x (i%period h) := by
      have q := Nat.div_add_mod i (period h)
      conv => lhs; rw [←q]
      rw [runAdd,(exactOrder l x (period h*(i/period h))).mpr (by simp)]
    rw [e]
    exact key _ (Nat.mod_lt _ (by unfold period;omega))
  · intro s x
    have j := spreadJumps l s x
    have r := l.step x
    obtain ⟨k,u⟩ := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp r)
    have : k=0 ∨ k= -1 := by
      rcases Int.lt_or_le k (-1) with t|t
      · have := Int.mul_le_mul_of_nonneg_left (show k≤ -2 by omega) (Int.le_of_lt p);omega
      · rcases Int.lt_or_le 0 k with t|t
        · have := Int.mul_le_mul_of_nonneg_left (show 1≤k by omega) (Int.le_of_lt p);omega
        · omega
    unfold step2
    rcases this with rfl|rfl <;> omega

/-- The reflected step from the `i`-th predecessor repeats the step from the `i`-th successor
of the reflected seed. -/
theorem backRun (l : Laws A h F) (x : X) (i : Nat) :
    Fibre.run F.f (A.rev (Fibre.run F.f (A.rev x) i)) i=x := by
  rw [reverseRun l,A.inv]

/-- Suppose the first `h` steps from every seed of weight divisible by `p` have increments
`1` or `1-p`. Then all orbits have consecutive weights exactly when the drops counted from
each seed and from its reflection number at most one together. -/
theorem seedTest (l : Laws A h F)
    (v : ∀ x, A.wt x%modulus h=0 → ∀ i, i<h → step2 A F h (Fibre.run F.f x i)) :
    Spread A F (modulus h-1) ↔
      ∀ x, A.wt x%modulus h=0 → fallsAlong A F h x h+fallsAlong A F h (A.rev x) h≤1 := by
  have p := room h
  have m : modulus h=2*(h:Int)+1 := by unfold modulus period;omega
  have revSeed : ∀ x, A.wt x%modulus h=0 → A.wt (A.rev x)%modulus h=0 := by
    intro x e;rw [A.flip];exact Int.emod_eq_zero_of_dvd (Int.dvd_neg.mpr (Int.dvd_of_emod_eq_zero e))
  -- the step which leads back from position `h` to position `-h`
  have closing : ∀ x, A.wt x%modulus h=0 →
      A.wt (F.f (Fibre.run F.f x h))-A.wt (Fibre.run F.f x h)=
        1-modulus h+modulus h*(fallsAlong A F h x h+fallsAlong A F h (A.rev x) h) := by
    intro x e
    have a := (alongSum x h (v x e)).1
    have b := (alongSum (A.rev x) h (v _ (revSeed x e))).1
    let y := A.rev (Fibre.run F.f (A.rev x) h)
    have c : F.f (Fibre.run F.f x h)=y := by
      have u : Fibre.run F.f y h=x := backRun l x h
      have w := l.cycle y
      rw [show period h=h+(h+1) by unfold period;omega,runAdd,u] at w
      exact w
    rw [c]
    have d : A.wt y= -A.wt (Fibre.run F.f (A.rev x) h) := A.flip _
    rw [d,a,b,A.flip,Int.mul_add];omega
  rw [←consecutiveSpread l]
  constructor
  · intro g x e
    have a := closing x e
    have b := g (Fibre.run F.f x h)
    have n := (alongSum x h (v x e)).2
    have n' := (alongSum (A.rev x) h (v _ (revSeed x e))).2
    unfold step2 at b
    rw [a] at b
    apply Classical.byContradiction
    intro w
    have := Int.mul_le_mul_of_nonneg_left
      (show 2≤fallsAlong A F h x h+fallsAlong A F h (A.rev x) h by omega) (Int.le_of_lt p)
    omega
  · intro g y
    -- `y` is the `i`-th image of a seed
    obtain ⟨x,i,e,u,t⟩ : ∃ x i, A.wt x%modulus h=0 ∧ i<period h ∧ Fibre.run F.f x i=y := by
      have r : ((-A.wt y)%modulus h).toNat<period h ∧
          ((((-A.wt y)%modulus h).toNat:Nat):Int)=(-A.wt y)%modulus h := by
        have := Int.emod_nonneg (-A.wt y) (Int.ne_of_gt p)
        have := Int.emod_lt_of_pos (-A.wt y) p
        unfold modulus at *;omega
      generalize ((-A.wt y)%modulus h).toNat=k at r
      have seed : A.wt (Fibre.run F.f y k)%modulus h=0 := by
        rw [stepRun l,r.2,Int.add_emod,Int.emod_emod,←Int.add_emod,show A.wt y+ -A.wt y=0 by omega];simp
      by_cases z : k=0
      · subst z;exact ⟨y,0,seed,by omega,rfl⟩
      · refine ⟨_,period h-k,seed,by omega,?_⟩
        rw [←runAdd,show k+(period h-k)=period h by omega,l.cycle]
    subst t
    rcases Nat.lt_trichotomy i h with a|a|a
    · exact v x e i a
    · subst a
      have a := closing x e
      have b := g x e
      have n := (alongSum x i (v x e)).2
      have n' := (alongSum (A.rev x) i (v _ (revSeed x e))).2
      have : fallsAlong A F i x i+fallsAlong A F i (A.rev x) i=0 ∨
        fallsAlong A F i x i+fallsAlong A F i (A.rev x) i=1 := by omega
      unfold step2
      rw [a]
      rcases this with q|q <;> rw [q] <;> omega
    · -- reflect the step into the first half of the reflected seed
      have j : period h-1-i<h := by unfold period at *;omega
      have w := v (A.rev x) (revSeed x e) _ j
      have pos : ∀ k, k≤period h → Fibre.run F.f x (period h-k)=A.rev (Fibre.run F.f (A.rev x) k) := by
        intro k q
        have c := backRun l x k
        have d := l.cycle (A.rev (Fibre.run F.f (A.rev x) k))
        rw [show period h=k+(period h-k) by omega,runAdd,c] at d
        exact d
      have a1 := pos (period h-1-i) (by omega)
      have a2 := pos (period h-1-i+1) (by omega)
      rw [show period h-(period h-1-i)=i+1 by omega,ranSucc] at a1
      rw [show period h-(period h-1-i+1)=i by omega,ranSucc] at a2
      unfold step2 at w ⊢
      rw [a1,a2,A.flip,A.flip]
      omega
#print axioms fallsQuotient
#print axioms seedTest
end
end OPAC.Variation.Perm
