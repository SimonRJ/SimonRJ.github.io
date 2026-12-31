import VariationSingle
import CoreStride

/-! Deficit two in the central coefficient. Insert the reflected
central E word with the same stride and fill all other rows by intervals. -/
namespace OPAC.Variation.Perm
open OPAC.Fibre OPAC.Port
noncomputable section
open Classical
variable {X Y : Type} {A : World X} {B : World Y} {F : Bij X X} {h : Nat} {b : Int}

def patch (b i : Int) := delta (-b) i-delta 0 i+delta b i

theorem patchExpansion (big : 2≤h) (b m : Int) :
    expand h b (patch b) m=shell h b 0 m := by
  have t : expand h b (patch b) m=
      expand h b (delta 0) (m+b)-expand h b (delta 0) m+expand h b (delta 0) (m-b) := by
    have a (s j : Int) : expand h b (delta j) s=expand h b (delta 0) (s-j) := by
      apply byTerms
      intro i _
      apply congrArg ind;apply propext;omega
    have c : expand h b (patch b) m=expand h b (delta (-b)) m-expand h b (delta 0) m+
        expand h b (delta b) m := by unfold expand patch;rw [totalAdd,totalSub]
    rw [c,a m (-b),a m b,Int.sub_neg]
  have e (j : Int) : expand h b (delta 0) j-expand h b (delta 0) (j-b)=
      ind (-(h*b)=j)-ind (((h:Int)+1)*b=j) := by
    rw [difference]
    have u : delta 0 (j+h*b)=ind (-(h*b)=j) := by
      apply congrArg ind;apply propext;omega
    have w : delta 0 (j+h*b-Fibre.width h b)=ind (((h:Int)+1)*b=j) := by
      apply congrArg ind;apply propext;unfold Fibre.width;grind
    rw [u,w]
  have a := e (m+b)
  have w := e m
  have k (j : Int) : ind (j=m+b)=ind (j-b=m) := by apply congrArg ind;apply propext;omega
  rw [Int.add_sub_cancel,k,k,show -(h*b)-b= -(((h:Int)+1)*b) by grind,
    show ((h:Int)+1)*b-b=h*b by grind] at a
  rw [t,shellExpansion big,Int.add_zero,restoreTerm]
  omega

theorem patchInput (big : 2≤h) (pb : 0<b) {C : Int → Int}
    (fin : finite C) (eq : A.n=expand h b C) (nn : ∀ i,0≤C i)
    (deficit : C 0=A.s-2) (near : 1≤C b) :
    SingleInput A h b 0 (fun i => C i-patch b i) := by
  have sy := centerSymm _ _ _ pb fin eq
  have a := nn 0
  constructor
  · obtain ⟨N,l⟩ := fin
    refine ⟨N+b.toNat+1,?_⟩
    intro i w
    dsimp only
    rw [l i (by omega)]
    unfold patch delta ind
    split <;> split <;> split <;> omega
  · intro i
    have e : i=b ∨ i= -b → 1≤C i := by
      rintro (rfl|rfl)
      · exact near
      · rw [sy];exact near
    have := nn i
    unfold patch delta ind
    split <;> split <;> split <;> omega
  · intro i
    rw [sy]
    have d (j : Int) : delta j (-i)=delta (-j) i := by apply congrArg ind;apply propext;omega
    simp only [patch,d,Int.neg_neg,Int.neg_zero];omega
  · intro i
    have e : expand h b (fun j => C j-patch b j) i=expand h b C i-expand h b (patch b) i :=
      totalSub _ _ _
    rw [eq,e,patchExpansion big]
    omega
  · omega
  · unfold patch delta ind
    split <;> split <;> split <;> omega

structure StrideLaws (A : World X) (h : Nat) (b : Int) (F : Bij X X) : Prop where
  step : ∀ x, (A.wt (F.f x)-A.wt x)%Fibre.width h b=b%Fibre.width h b
  per : ∀ x k, Fibre.run F.f x k=x ↔ k%period h=0
  flip : ∀ x, F.f (A.rev x)=A.rev (F.g x)

/-- Only one orbit may lie outside the prescribed interval form.
For every other orbit all of its weights are given explicitly. -/
def OffOne (A : World X) (h : Nat) (b : Int) (F : Bij X X) :=
  ∃ z, ∀ x, (∀ j, Fibre.run F.f z j≠x) →
    ∃ c, ∀ m, (∃ k, A.wt (Fibre.run F.f x k)=m) ↔
      ∃ i : Idx h, c+shift h b i.val=m

private theorem moveScaled (big : 2≤h) (b : Int) (j : Bool) (i : Idx h) :
    (offset j (next i)*b-offset j i*b)%Fibre.width h b=b%Fibre.width h b := by
  rw [←Int.sub_mul,offsetStep big,show Fibre.width h b=modulus h*b by
    unfold Fibre.width modulus period;simp]
  have z : ((1-modulus h)*b)%(modulus h*b)=b%(modulus h*b) := by
    rw [Int.sub_mul,Int.one_mul,Int.sub_emod_right]
  have w : ((modulus h+1)*b)%(modulus h*b)=b%(modulus h*b) := by
    rw [Int.add_mul,Int.one_mul,Int.add_comm,Int.add_emod_right]
  split <;> repeat' first | split | exact z | exact w | rw [Int.one_mul]

private theorem rwWeight (B : World Y) (b : Int) (j : Y ⊕ Unit) (i : Idx h) :
    rowWeight B b 0 j i=(mixed B dot).wt j + offset (isBent j) i*b := by
  cases j
  · rfl
  · simp [rowWeight,wing,mixed,dot,isBent,offset]
    split <;> try split
    all_goals grind

theorem repairedLaws (big : 2≤h) (d : A.Iso (singleDeck big B b 0)) :
    StrideLaws A h b (turn d.toBij) ∧ OffOne A h b (turn d.toBij) := by
  constructor
  · refine ⟨?_,exactPeriod _,?_⟩
    · intro x
      rw [←d.weight,←d.weight x]
      change ((singleDeck big B b 0).wt (d.toBij.f ((turn d.toBij).f x))-
        (singleDeck big B b 0).wt (d.toBij.f x))%Fibre.width h b=_
      rw [turnF]
      simp only [singleDeck,rwWeight]
      rw [show ∀ a b c : Int,a+b-(a+c)=b-c by intros;omega]
      exact moveScaled big b _ _
    · intro x
      apply inject d.toBij
      rw [turnF,d.comm,d.comm,turnG]
      exact Prod.ext rfl (nextRev _)
  · let z := d.g (Sum.inr (),⟨0,by omega⟩)
    refine ⟨z,?_⟩
    intro x ex
    obtain ⟨j,u⟩ : ∃ j, (d.f x).1=Sum.inl j := by
      cases e : (d.f x).1 with
      | inl j => exact ⟨j,rfl⟩
      | inr t =>
        cases t
        obtain ⟨i,w⟩ := getSlot d.toBij z x (by
          change (d.f (d.g _)).1=(d.f x).1;rw [d.right,e])
        exact False.elim (ex _ w)
    refine ⟨B.wt j,?_⟩
    intro m
    constructor
    · rintro ⟨k,rfl⟩
      have r := (turnIndex d.toBij x k).1.trans u
      refine ⟨(d.f (Fibre.run (turn d.toBij).f x k)).2,?_⟩
      rw [←d.weight]
      simp only [singleDeck,r]
      rfl
    · rintro ⟨i,rfl⟩
      let y := d.g (Sum.inl j,i)
      have e : d.f y=(Sum.inl j,i) := d.right _
      obtain ⟨k,w⟩ := getSlot d.toBij x y (by change (d.f x).1=(d.f y).1;rw [u,e])
      exact ⟨k.val,by rw [w,←d.weight,e];rfl⟩

theorem repairedBounds (big : 2≤h) (pb : 0<b) (d : A.Iso (singleDeck big B b 0)) :
    Spread A (turn d.toBij) (b*(modulus h+1)) ∧ Jumps A (turn d.toBij) (b*(modulus h+1)) := by
  have w (x y : X) (e : (d.f y).1=(d.f x).1) :
      A.wt y-A.wt x≤b*(modulus h+1) := by
    rw [←d.weight y,←d.weight x]
    simp only [singleDeck,rwWeight,e]
    let j := isBent (d.f x).1
    have a : offset j (d.f y).2-offset j (d.f x).2 ≤ modulus h+1 := by
      have := offsetRange j (d.f x).2
      have := offsetRange j (d.f y).2
      unfold modulus period;omega
    have u := Int.mul_le_mul_of_nonneg_right a (Int.le_of_lt pb)
    rw [Int.sub_mul,Int.mul_comm (modulus h+1) b] at u
    unfold j at u
    omega
  constructor
  · exact fun x i => w _ _ (turnIndex d.toBij x i).1
  · intro x
    have e := (turnIndex d.toBij x 1).1
    have a : A.wt ((turn d.toBij).f x)-A.wt x≤b*(modulus h+1) := w _ _ e
    have b : A.wt x-A.wt ((turn d.toBij).f x)≤b*(modulus h+1) := w _ _ e.symm
    omega

theorem repairUpper (big : 2≤h) (pb : 0<b) {C : Int → Int}
    (fin : finite C) (eq : A.n=expand h b C) (nn : ∀ i,0≤C i)
    (deficit : C 0=A.s-2) (near : 1≤C b) :
    ∃ F, StrideLaws A h b F ∧ OffOne A h b F ∧
      Spread A F (b*(modulus h+1)) ∧ Jumps A F (b*(modulus h+1)) := by
  obtain ⟨Y,B,⟨d⟩⟩ := singleAllocate big (patchInput big pb fin eq nn deficit near)
  obtain ⟨a,u⟩ := repairedLaws big d
  exact ⟨_,a,u,repairedBounds big pb d⟩

#print axioms patchInput
#print axioms repairUpper
end
end OPAC.Variation.Perm
