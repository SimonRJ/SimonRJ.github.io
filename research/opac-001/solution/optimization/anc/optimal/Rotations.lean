import Positions
import Closure
/-! Rotation of positions on words with two and three ones. The laws hold, while the largest
jump on words with three ones is not the least possible one. -/
namespace OPAC.Words
open OPAC.Fibre OPAC.Variation.Perm Classical
noncomputable section

theorem inWindow {p y : Int} (a : 0≤y) (b : y<p) : y%p=y := Int.emod_eq_of_lt a b
theorem backShift {p t y : Int} (a : 0≤y) (b : y<p) (c : 0≤t) (d : t<p) :
    (y-t)%p=if t≤y then y-t else y-t+p := by
  split
  · exact inWindow (by omega) (by omega)
  · rw [←Int.add_emod_right];exact inWindow (by omega) (by omega)

/-- Move every position `t` places in a cycle of length `p` and sort. -/
def turn3 (p t : Int) (x : R) : R :=
  if x.2.2+t<p then (x.1+t,x.2.1+t,x.2.2+t) else
  if x.2.1+t<p then (x.2.2+t-p,x.1+t,x.2.1+t) else
  if x.1+t<p then (x.2.1+t-p,x.2.2+t-p,x.1+t) else (x.1+t-p,x.2.1+t-p,x.2.2+t-p)
def has3 (y : Int) (x : R) := y=x.1 ∨ y=x.2.1 ∨ y=x.2.2
theorem ext3 {n : Nat} {x z : R} (a : good n x) (b : good n z)
    (e : ∀ y : Int, 0≤y → y<n → (has3 y x ↔ has3 y z)) : x=z := by
  unfold good at a b
  have e1 := e x.1 (by omega) (by omega)
  have e2 := e x.2.1 (by omega) (by omega)
  have e3 := e x.2.2 (by omega) (by omega)
  have e4 := e z.1 (by omega) (by omega)
  have e5 := e z.2.1 (by omega) (by omega)
  have e6 := e z.2.2 (by omega) (by omega)
  unfold has3 at *
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> omega

section
variable {h t : Nat}
theorem turnGood (hi : t<2*h+1) (x : Word h) : good (2*h+1) (turn3 (2*h+1) t x.val) := by
  have := x.property
  unfold good at *
  unfold turn3
  split
  · dsimp only;omega
  · split
    · dsimp only;omega
    · split <;> dsimp only <;> omega
theorem turnBack {x : R} (u : 0≤x.1) (v : x.2.2<2*(h:Int)+1) (w : x.1<x.2.1) (z : x.2.1<x.2.2) (r : Int)
    (_ : 0<r) (_ : r<2*(h:Int)+1) :
    turn3 (2*h+1) (2*h+1-r) (turn3 (2*h+1) r x)=x := by
  obtain ⟨a,b,c⟩ := x
  dsimp only at u v w z
  unfold turn3
  dsimp only
  by_cases p : c+r<2*(h:Int)+1
  · simp only [p,ite_true]
    simp only [show ¬c+r+(2*(h:Int)+1-r)<2*(h:Int)+1 by omega,show ¬b+r+(2*(h:Int)+1-r)<2*(h:Int)+1 by omega,
      show ¬a+r+(2*(h:Int)+1-r)<2*(h:Int)+1 by omega,ite_false,Prod.mk.injEq]
    omega
  · by_cases q : b+r<2*(h:Int)+1
    · simp only [p,q,ite_true,ite_false]
      simp only [show ¬b+r+(2*(h:Int)+1-r)<2*(h:Int)+1 by omega,show ¬a+r+(2*(h:Int)+1-r)<2*(h:Int)+1 by omega,
        show c+r-(2*(h:Int)+1)+(2*(h:Int)+1-r)<2*(h:Int)+1 by omega,ite_false,ite_true,Prod.mk.injEq]
      omega
    · by_cases s : a+r<2*(h:Int)+1
      · simp only [p,q,s,ite_true,ite_false]
        simp only [show ¬a+r+(2*(h:Int)+1-r)<2*(h:Int)+1 by omega,
          show c+r-(2*(h:Int)+1)+(2*(h:Int)+1-r)<2*(h:Int)+1 by omega,ite_false,ite_true,Prod.mk.injEq]
        omega
      · simp only [p,q,s,ite_false]
        simp only [show c+r-(2*(h:Int)+1)+(2*(h:Int)+1-r)<2*(h:Int)+1 by omega,ite_true,Prod.mk.injEq]
        omega

def rotation (h t : Nat) (lo : 0<t) (hi : t<2*h+1) : Bij (Word h) (Word h) where
  f x := ⟨turn3 (2*h+1) t x.val,turnGood hi x⟩
  g x := ⟨turn3 (2*h+1) (2*h+1-t) x.val,by
    have := turnGood (h:=h) (t:=2*h+1-t) (by omega) x
    rwa [show ((2*h+1-t:Nat):Int)=2*(h:Int)+1-t by omega] at this⟩
  left x := by
    have := x.property;unfold good at this
    exact Subtype.ext (turnBack this.1 (by omega) this.2.1 this.2.2.1 t (by omega) (by omega))
  right x := by
    have := x.property;unfold good at this
    have u := turnBack this.1 (h:=h) (by omega) this.2.1 this.2.2.1 (2*(h:Int)+1-t) (by omega) (by omega)
    rw [show 2*(h:Int)+1-(2*(h:Int)+1-t)=t by omega] at u
    exact Subtype.ext u

theorem hasTurn {x : R} (g : good (2*h+1) x) (hi : t<2*h+1) {y : Int} (a : 0≤y) (b : y<2*(h:Int)+1) :
    has3 y (turn3 (2*h+1) t x) ↔ has3 ((y-t)%(2*h+1)) x := by
  rw [backShift a b (by omega) (by omega)]
  unfold good at g
  unfold turn3 has3
  split
  · dsimp only;split <;> omega
  · split
    · dsimp only;split <;> omega
    · split <;> dsimp only <;> split <;> omega

theorem hasRun (lo : 0<t) (hi : t<2*h+1) (x : Word h) (k : Nat) {y : Int} (a : 0≤y) (b : y<2*(h:Int)+1) :
    has3 y (Fibre.run (rotation h t lo hi).f x k).val ↔ has3 ((y-k*t)%(2*h+1)) x.val := by
  induction k generalizing y with
  | zero => simp [inWindow a b]
  | succ k ih =>
    rw [ranSucc]
    change has3 y (turn3 (2*h+1) t _) ↔ _
    rw [hasTurn (Fibre.run (rotation h t lo hi).f x k).property hi a b,
      ih (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ (by omega))]
    rw [Int.emod_sub_emod,show y-t-k*t=y-((k+1:Nat):Int)*t by rw [Int.natCast_succ,Int.add_mul];omega]

/-- Rotation by an inverse `t` of three modulo `p` satisfies the laws. -/
theorem rotationLaws (lo : 0<t) (hi : t<2*h+1) {j : Int} (e : 3*(t:Int)=1+(2*h+1)*j) :
    Variation.Perm.Laws (space h) h (rotation h t lo hi) := by
  have m : modulus h=2*(h:Int)+1 := by unfold modulus period;omega
  refine ⟨?_,?_,?_⟩
  · intro x
    rw [m]
    have : ∃ k : Int, val (turn3 (2*h+1) t x.val)-val x.val=3*t+(2*(h:Int)+1)*k := by
      unfold turn3 val
      split
      · exact ⟨0,by dsimp only;omega⟩
      · split
        · exact ⟨-1,by dsimp only;omega⟩
        · split
          · exact ⟨-2,by dsimp only;omega⟩
          · exact ⟨-3,by dsimp only;omega⟩
    obtain ⟨k,u⟩ := this
    change ((val (turn3 (2*h+1) t x.val)-3*h)-(val x.val-3*h))%_=_
    rw [show (val (turn3 (2*h+1) t x.val)-3*h)-(val x.val-3*h)=1+(2*(h:Int)+1)*(j+k) by
      rw [Int.mul_add];omega]
    simp
  · intro x
    apply Subtype.ext
    apply ext3 (Subtype.property _) x.property
    intro y a b
    rw [hasRun lo hi x _ a (by omega)]
    rw [show y-(period h:Int)*t=y+(2*(h:Int)+1)*(-t) by
      rw [Int.mul_neg];unfold period;rw [show ((2*h+1:Nat):Int)=2*(h:Int)+1 by omega];omega]
    rw [Int.add_mul_emod_self_left,inWindow a (by omega)]
  · intro x
    apply Subtype.ext
    have := x.property
    obtain ⟨⟨a,b,c⟩,g⟩ := x
    unfold good at g
    dsimp only at g
    simp only [rotation,space,reflect,mirror,turn3]
    by_cases p : a+(2*(h:Int)+1-t)<2*h+1 <;> by_cases q : b+(2*(h:Int)+1-t)<2*h+1 <;>
      by_cases r : c+(2*(h:Int)+1-t)<2*h+1 <;> simp only [p,q,r,ite_true,ite_false] <;>
      (repeat' split) <;> simp only [Prod.mk.injEq] <;> omega

/-- For `p=6m-1` and `p=6m+1` with `m≥2` the jump bound `p+1` fails for rotation by the
inverse of three, although rotation is admissible. -/
theorem rotationJump {m : Nat} (big : 2≤m) (c : (h+1=3*m ∧ t=2*m) ∨ (h=3*m ∧ t=4*m+1)) :
    ∃ (lo : 0<t) (hi : t<2*h+1), Variation.Perm.Laws (space h) h (rotation h t lo hi) ∧
      (∀ b, Jumps (space h) (rotation h t lo hi) b →
        (if h=3*m then 2*modulus h+1 else 2*modulus h-1)≤b) ∧
      ¬Jumps (space h) (rotation h t lo hi) (modulus h+1) := by
  have u : modulus h=2*(h:Int)+1 := by unfold modulus period;omega
  have lo : 0<t := by omega
  have hi : t<2*h+1 := by omega
  have key : ∀ b, Jumps (space h) (rotation h t lo hi) b →
      (if h=3*m then 2*modulus h+1 else 2*modulus h-1)≤b := by
    intro b j
    rcases c with ⟨a,e⟩|⟨a,e⟩
    · rw [ite_eq_right (by omega)]
      have := j ⟨(2*(h:Int)-2,2*(h:Int)-1,2*(h:Int)),by unfold good;dsimp only;omega⟩
      simp only [space,rotation,turn3] at this
      rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)] at this
      simp only [val] at this
      omega
    · rw [ite_eq_left a]
      have := j ⟨(0,1,2),by unfold good;dsimp only;omega⟩
      simp only [space,rotation,turn3] at this
      rw [ite_eq_left (by omega)] at this
      simp only [val] at this
      omega
  refine ⟨lo,hi,?_,key,?_⟩
  · rcases c with ⟨a,e⟩|⟨a,e⟩
    · exact rotationLaws lo hi (j:=1) (by omega)
    · exact rotationLaws lo hi (j:=2) (by omega)
  · intro j
    have := key _ j
    split at this <;> omega
end

/-! Rotation by the inverse of two on words with two ones. -/
def shiftTwo (h : Nat) (x : Int) : Int := if x<0 then x+h+1 else x-h
def backTwo (h : Nat) (y : Int) : Int := if 0<y then y-h-1 else y+h
def order (x : Int × Int) : Int × Int := if x.1<x.2 then x else (x.2,x.1)
def moveTwo (g : Int → Int) (x : Int × Int) := order (g x.1,g x.2)
def has2 (y : Int) (x : Int × Int) := y=x.1 ∨ y=x.2
theorem ext2 {x z : Int × Int} (a : x.1<x.2) (b : z.1<z.2)
    (e : ∀ y, has2 y x ↔ has2 y z) : x=z := by
  have e1 := e x.1
  have e2 := e x.2
  have e4 := e z.1
  have e5 := e z.2
  unfold has2 at *
  refine Prod.ext ?_ ?_ <;> omega

def rotateTwo (h : Nat) : Bij (Pair h) (Pair h) where
  f x := ⟨moveTwo (shiftTwo h) x.val,by
    have := x.property;unfold moveTwo order shiftTwo;dsimp only
    split <;> split <;> split <;> dsimp only <;> omega⟩
  g x := ⟨moveTwo (backTwo h) x.val,by
    have := x.property;unfold moveTwo order backTwo;dsimp only
    split <;> split <;> split <;> dsimp only <;> omega⟩
  left x := by
    obtain ⟨⟨a,b⟩,g⟩ := x
    dsimp only at g
    apply Subtype.ext
    unfold moveTwo order shiftTwo backTwo
    dsimp only
    by_cases u : a<0 <;> by_cases v : b<0 <;> simp only [u,v,ite_true,ite_false] <;>
      (split <;> dsimp only <;> split <;> split <;> split <;> simp only [Prod.mk.injEq] <;> omega)
  right x := by
    obtain ⟨⟨a,b⟩,g⟩ := x
    dsimp only at g
    apply Subtype.ext
    unfold moveTwo order shiftTwo backTwo
    dsimp only
    by_cases u : 0<a <;> by_cases v : 0<b <;> simp only [u,v,ite_true,ite_false] <;>
      (split <;> dsimp only <;> split <;> split <;> split <;> simp only [Prod.mk.injEq] <;> omega)

theorem hasMove {h : Nat} {x : Pair h} {y : Int} (a : -(h:Int)≤y) (b : y≤h) :
    has2 y ((rotateTwo h).f x).val ↔ has2 (backTwo h y) x.val := by
  have := x.property
  simp only [rotateTwo,moveTwo,order,shiftTwo,backTwo,has2]
  repeat' split
  all_goals dsimp only at *
  all_goals omega

/-- Position `y` moved back `k` times, written with a representative in the window. -/
theorem hasMoves {h : Nat} (x : Pair h) (k : Nat) {y : Int} (a : -(h:Int)≤y) (b : y≤h) :
    has2 y (Fibre.run (rotateTwo h).f x k).val ↔
      has2 ((y+h-k*(h+1))%(2*h+1)-h) x.val := by
  induction k generalizing y with
  | zero =>
    simp only [Int.natCast_zero,Int.zero_mul,Int.sub_zero]
    rw [inWindow (by omega) (by omega),show y+h-h=y by omega];rfl
  | succ k ih =>
    rw [ranSucc,hasMove a b,ih (by unfold backTwo;split <;> omega) (by unfold backTwo;split <;> omega)]
    have : (backTwo h y+h-k*(h+1))%(2*h+1)=(y+h-((k+1:Nat):Int)*(h+1))%(2*h+1) := by
      rw [Int.natCast_succ,Int.add_mul]
      unfold backTwo;split
      · congr 1;omega
      · rw [show y+h+h-k*(h+1)=y+h-(k*((h:Int)+1)+1*(h+1))+(2*(h:Int)+1) by omega,Int.add_emod_right]
    rw [this]

theorem twoLaws {h : Nat} (_ : 1≤h) : Variation.Perm.Laws (pairSpace h) h (rotateTwo h) := by
  have m : modulus h=2*(h:Int)+1 := by unfold modulus period;omega
  refine ⟨?_,?_,?_⟩
  · intro x
    rw [m]
    have : ∃ k : Int, (pairSpace h).wt ((rotateTwo h).f x)-(pairSpace h).wt x=1+(2*(h:Int)+1)*k := by
      obtain ⟨⟨a,b⟩,g⟩ := x
      dsimp only at g
      simp only [pairSpace,rotateTwo,moveTwo,order,shiftTwo]
      by_cases u : a<0 <;> by_cases v : b<0
      · exact ⟨1,by simp only [u,v,ite_true];split <;> dsimp only <;> omega⟩
      · exact ⟨0,by simp only [u,v,ite_true,ite_false];split <;> dsimp only <;> omega⟩
      · omega
      · exact ⟨-1,by simp only [u,v,ite_false];split <;> dsimp only <;> omega⟩
    obtain ⟨k,u⟩ := this
    rw [u];simp
  · intro x
    apply Subtype.ext
    apply ext2 (Fibre.run (rotateTwo h).f x (period h)).property.2.1 x.property.2.1
    intro y
    by_cases w : -(h:Int)≤y ∧ y≤h
    · rw [hasMoves x _ w.1 w.2]
      rw [show y+h-(period h:Int)*(h+1)=y+h+(2*(h:Int)+1)*(-(h+1)) by
        rw [Int.mul_neg];unfold period;rw [show ((2*h+1:Nat):Int)=2*(h:Int)+1 by omega];omega]
      rw [Int.add_mul_emod_self_left,inWindow (by omega) (by omega),show y+h-h=y by omega]
    · have := x.property
      have := (Fibre.run (rotateTwo h).f x (period h)).property
      unfold has2
      omega
  · intro x
    obtain ⟨⟨a,b⟩,g⟩ := x
    dsimp only at g
    apply Subtype.ext
    simp only [pairSpace,rotateTwo,moveTwo,order,shiftTwo,backTwo]
    by_cases u : 0<a <;> by_cases v : 0<b
    all_goals simp only [show (-b<0)=(0<b) by simp only [eq_iff_iff];omega,
      show (-a<0)=(0<a) by simp only [eq_iff_iff];omega,u,v,ite_true,ite_false]
    all_goals (split <;> split <;> dsimp only <;> simp only [Prod.mk.injEq] <;> omega)

/-- The histogram quotient for two ones. -/
def comb (h : Nat) (i : Int) : Int := if i.natAbs+1≤h ∧ (i-h)%2=1 then 1 else 0
def amount (h : Nat) (w : Int) : Int := max 0 (h-(w.natAbs/2:Nat))
theorem twoCount (h : Nat) (w : Int) : (pairSpace h).n w=if w.natAbs<2*h then amount h w else 0 := by
  let c : Nat := if w.natAbs<2*h then (amount h w).toNat else 0
  let k := fun i : Nat => ((max (-(h:Int)) (w-h)+i : Int),w-(max (-(h:Int)) (w-h)+i))
  have d : ((List.range c).map k).Nodup :=
    ndmap List.nodup_range (by intro i j e;simp only [k,Prod.mk.injEq] at e;omega)
  let l := ((pairSpace h).all.filter (fun x => decide ((pairSpace h).wt x=w)))
  have dl : (l.map Subtype.val).Nodup := ndmap ((pairSpace h).nodup.filter _) fun _ _ e => Subtype.ext e
  have e := (List.perm_ext_iff_of_nodup dl d).mpr (by
    intro x
    simp only [l,List.mem_map,List.mem_filter,decide_eq_true_eq,List.mem_range,k,Prod.ext_iff]
    constructor
    · rintro ⟨y,⟨_,b⟩,u,v⟩
      have := y.property
      have b' : y.val.1+y.val.2=w := b
      refine ⟨(x.1-max (-(h:Int)) (w-h)).toNat,?_,?_,?_⟩
      · simp only [c,amount];split <;> omega
      · omega
      · omega
    · rintro ⟨i,b,u,v⟩
      simp only [c,amount] at b
      split at b
      · exact ⟨⟨x,by omega⟩,⟨(pairSpace h).full _,by simp only [pairSpace];omega⟩,rfl,rfl⟩
      · omega)
  have g := e.length_eq
  simp only [List.length_map,List.length_range,l] at g
  have q : (pairSpace h).n w=num (pairSpace h).toEnum (fun x => (pairSpace h).wt x=w) := rfl
  rw [q,numLen]
  refine Eq.trans (congrArg Int.ofNat (by refine Eq.trans (congrArg List.length (List.filter_congr fun x _ => ?_)) g;exact decide_eq_decide.mpr Iff.rfl)) ?_
  change (c:Int)=_
  simp only [c,amount];split <;> omega

theorem twoQuotient {h : Nat} (_ : 1≤h) : (pairSpace h).n=expand h 1 (comb h) := by
  apply OPAC.Fibre.diffUnique (P:=1) (by decide) (OPAC.Fibre.bounded _)
    (finiteExpand ⟨h,fun i u => by unfold comb;rw [ite_eq_right (by omega)]⟩ h)
  intro m
  rw [difference,twoCount,twoCount]
  unfold comb amount width
  repeat' split
  all_goals omega

theorem twoFixed (h : Nat) : (pairSpace h).s=h := by
  let l := ((pairSpace h).all.filter (fun x => decide ((pairSpace h).rev x=x)))
  let k := fun i : Nat => (-((i:Int)+1),((i:Int)+1))
  have d : ((List.range h).map k).Nodup :=
    ndmap List.nodup_range (by intro i j e;simp only [k,Prod.mk.injEq] at e;omega)
  have dl : (l.map Subtype.val).Nodup := ndmap ((pairSpace h).nodup.filter _) fun _ _ e => Subtype.ext e
  have e := (List.perm_ext_iff_of_nodup dl d).mpr (by
    intro x
    simp only [l,List.mem_map,List.mem_filter,decide_eq_true_eq,List.mem_range,k,Prod.ext_iff]
    constructor
    · rintro ⟨y,⟨_,b⟩,u,v⟩
      have := y.property
      have b' := congrArg (fun z : Pair h => z.val.1) b
      simp only [pairSpace] at b'
      exact ⟨(x.2-1).toNat,by omega,by omega,by omega⟩
    · rintro ⟨i,b,u,v⟩
      refine ⟨⟨x,by omega⟩,⟨(pairSpace h).full _,?_⟩,rfl,rfl⟩
      apply Subtype.ext
      apply Prod.ext <;> simp only [pairSpace] <;> omega)
  have g := e.length_eq
  simp only [List.length_map,List.length_range,l] at g
  have q : (pairSpace h).s=num (pairSpace h).toEnum (fun x => (pairSpace h).rev x=x) := rfl
  rw [q,numLen]
  exact congrArg Int.ofNat (by refine Eq.trans (congrArg List.length (List.filter_congr fun x _ => ?_)) g;exact decide_eq_decide.mpr Iff.rfl)

/-- Words with two ones. The quotient has only the coefficients zero and one, there are `h`
fixed words, an admissible action exists, and every admissible action has greatest spread
exactly `2(p-2)`. In particular none has spread at most `p+1` once `p≥7`. -/
theorem twoOnes {h : Nat} (big : 1≤h) :
    (pairSpace h).n=expand h 1 (comb h) ∧ (∀ i, 0≤comb h i) ∧ (pairSpace h).s=h ∧
    (∃ F, Variation.Perm.Laws (pairSpace h) h F) ∧
    (∀ F, Variation.Perm.Laws (pairSpace h) h F →
      ∀ b, Spread (pairSpace h) F b ↔ 2*(modulus h-2)≤b) ∧
    (3≤h → ¬∃ F, Variation.Perm.Laws (pairSpace h) h F ∧ Spread (pairSpace h) F (modulus h+1)) := by
  refine ⟨twoQuotient big,fun i => by unfold comb;split <;> omega,twoFixed h,
    ⟨_,twoLaws big⟩,fun F l b => twoSpread big l b,?_⟩
  rintro v ⟨F,l,s⟩
  have := (twoSpread big l _).mp s
  unfold modulus period at this
  omega
#print axioms rotationJump
#print axioms twoOnes
end
end OPAC.Words
