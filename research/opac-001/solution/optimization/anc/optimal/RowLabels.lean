import InventoryB
namespace OPAC.Variation.Perm
open OPAC.Steps OPAC.Jumps OPAC.Fibre
noncomputable section
open Classical
set_option linter.unusedSectionVars false
variable {X Y Z Y' Z' : Type} {A : World X} {F : Bij X X} {h : Nat}
variable {B : World Y} {D : World Z} {B' : World Y'} {D' : World Z'}

def rowLift (big : 1≤h) (u : B.Iso B') (v : D.Iso D') :
    (deck big B D).Iso (deck big B' D') where
  f x := (Sum.map u.f v.f x.1,x.2)
  g x := (Sum.map u.g v.g x.1,x.2)
  left x := by rcases x with ⟨a,i⟩;cases a <;> simp [u.left,v.left]
  right x := by rcases x with ⟨a,i⟩;cases a <;> simp [u.right,v.right]
  comm x := by
    rcases x with ⟨a,i⟩
    cases a with
    | inl y => exact congrArg (fun z => (Sum.inl z,backwards i)) (u.comm y)
    | inr y => exact congrArg (fun z => (Sum.inr z,backwards i)) (v.comm y)
  weight x := by
    rcases x with ⟨a,i⟩
    cases a with
    | inl y => exact congrArg (· + offset false i) (u.weight y)
    | inr y => exact congrArg (· + offset true i) (v.weight y)

theorem liftTurn (big : 1≤h) (d : A.Iso (deck big B D)) (u : B.Iso B') (v : D.Iso D') :
    turn (d.chain (rowLift big u v)).toBij=turn d.toBij := by
  apply bijExt
  intro x
  apply inject (d.chain (rowLift big u v)).toBij
  rw [turnF]
  change _=(rowLift big u v).f (d.toBij.f ((turn d.toBij).f x))
  rw [turnF]
  rfl

def zeroI (h : Nat) : Idx h := ⟨0,by omega⟩
variable {big : 1≤h}
def between (d e : A.Iso (deck big B D)) (y : Y ⊕ Z) :=
  (e.f (d.g (y,zeroI h))).1

theorem commonOrbitRow (d e : A.Iso (deck big B D)) (same : turn d.toBij=turn e.toBij)
    (y : Y ⊕ Z) (i : Idx h) :
    (e.f (d.g (y,i))).1=between d e y := by
  let x := d.g (y,zeroI h)
  have v : d.f x=(y,zeroI h) := d.right _
  obtain ⟨a,b⟩ := turnIndex d.toBij x i.val
  change (d.f _).1=(d.f x).1 at a
  change (d.f _).2.val=((d.f x).2.val+i.val)%(2*h+1) at b
  rw [v] at a b
  have w : Fibre.run (turn d.toBij).f x i.val=d.g (y,i) := by
    apply inject d.toBij
    change d.f _=d.f (d.g _)
    rw [d.right]
    exact Prod.ext a (Subtype.ext (b.trans (by simpa [zeroI] using Nat.mod_eq_of_lt i.property)))
  rw [same] at w
  rw [←w]
  exact (turnIndex e.toBij x i.val).1

theorem sameRow (d e : A.Iso (deck big B D)) (same : turn d.toBij=turn e.toBij)
    (y : Y ⊕ Z) (i : Idx h) :
    (e.f (d.g (y,i))).1=between d e y ∧ isBent (between d e y)=isBent y ∧
    (mixed B D).wt (between d e y)=(mixed B D).wt y ∧
    e.f (d.g (y,i))=(between d e y,i) := by
  have wt (u v : A.Iso (deck big B D)) (a : Y ⊕ Z) (k : Idx h) :
      (deck big B D).wt (v.f (u.g (a,k)))=(deck big B D).wt (a,k) := by
    rw [v.weight,←u.weight (u.g _),u.right]
  let z := between d e y
  have rev : between e d z=y := by
    have t := commonOrbitRow e d same.symm z (e.f (d.g (y,zeroI h))).2
    change (d.f (e.g (e.f (d.g (y,zeroI h))))).1=between e d z at t
    rw [e.left,d.right] at t
    exact t.symm
  have sub (u v : A.Iso (deck big B D)) (s : turn u.toBij=turn v.toBij) (a : Y ⊕ Z) (m : Int)
      (mem : m∈paperWord (modulus h) h ((mixed B D).wt a) (isBent a)) :
      m∈paperWord (modulus h) h ((mixed B D).wt (between u v a)) (isBent (between u v a)) := by
    obtain ⟨k,rfl⟩ := (offsetSupport big _ _ _).mpr mem
    apply (offsetSupport big _ _ _).mp
    refine ⟨(v.f (u.g (a,k))).2,?_⟩
    rw [←commonOrbitRow u v s a k]
    exact wt u v a k
  have r := shapeUnique (j:=(mixed B D).wt z) (k:=(mixed B D).wt y)
    (b:=isBent z) (c:=isBent y) big (fun m => ⟨fun v => rev ▸ sub e d same.symm z m v,sub d e same y m⟩)
  refine ⟨commonOrbitRow d e same y i,r.2,r.1,Prod.ext (commonOrbitRow d e same y i) ?_⟩
  have t := wt d e y i
  change (mixed B D).wt (e.f (d.g (y,i))).1 +offset (isBent (e.f (d.g (y,i))).1) (e.f (d.g (y,i))).2 =
    (mixed B D).wt y+offset (isBent y) i at t
  unfold z at r
  rw [commonOrbitRow d e same y i,r.1,r.2] at t
  exact offsetInj big _ _ _ (Int.add_left_cancel t)

theorem betweenComm (d e : A.Iso (deck big B D)) (s : turn d.toBij=turn e.toBij)
    (y : Y ⊕ Z) :
    between d e ((mixed B D).rev y)=(mixed B D).rev (between d e y) := by
  have t := (d.back.chain e).comm (y,zeroI h)
  change e.f (d.g ((mixed B D).rev y,backwards (zeroI h)))=
    (deck big B D).rev (e.f (d.g (y,zeroI h))) at t
  rw [(sameRow d e s _ _).2.2.2,(sameRow d e s y _).2.2.2] at t
  exact congrArg Prod.fst t

theorem betweenInv (d e : A.Iso (deck big B D)) (s : turn d.toBij=turn e.toBij)
    (y : Y ⊕ Z) : between e d (between d e y)=y := by
  have t := (sameRow d e s y (zeroI h)).2.2.2
  change (d.f (e.g (between d e y,zeroI h))).1=y
  rw [←t,e.left,d.right]


theorem inlExists (d e : A.Iso (deck big B D)) (s : turn d.toBij=turn e.toBij)
    (x : Y) : ∃ t : Y, between d e (Sum.inl x)=Sum.inl t := by
  have v := (sameRow d e s (Sum.inl x) (zeroI h)).2.1
  cases p : between d e (Sum.inl x) <;> simp [p,isBent] at *
def inlIso (d e : A.Iso (deck big B D)) (s : turn d.toBij=turn e.toBij) : B.Iso B where
  f x := choose (inlExists d e s x)
  g x := choose (inlExists e d s.symm x)
  left x := by
    apply Sum.inl.inj (β:=Z)
    rw [←choose_spec (inlExists e d s.symm _),←choose_spec (inlExists d e s x),betweenInv d e s]
  right x := by
    apply Sum.inl.inj (β:=Z)
    rw [←choose_spec (inlExists d e s _),←choose_spec (inlExists e d s.symm x),betweenInv e d s.symm]
  weight x := by
    have v := (sameRow d e s (Sum.inl x) (zeroI h)).2.2.1
    rw [choose_spec (inlExists d e s x)] at v
    exact v
  comm x := by
    have v := betweenComm d e s (Sum.inl x)
    change between d e (Sum.inl (B.rev x))=_ at v
    rw [choose_spec (inlExists d e s _),choose_spec (inlExists d e s x)] at v
    exact Sum.inl.inj v

theorem inrExists (d e : A.Iso (deck big B D)) (s : turn d.toBij=turn e.toBij)
    (x : Z) : ∃ t : Z, between d e (Sum.inr x)=Sum.inr t := by
  have v := (sameRow d e s (Sum.inr x) (zeroI h)).2.1
  cases p : between d e (Sum.inr x) <;> simp [p,isBent] at *
def inrIso (d e : A.Iso (deck big B D)) (s : turn d.toBij=turn e.toBij) : D.Iso D where
  f x := choose (inrExists d e s x)
  g x := choose (inrExists e d s.symm x)
  left x := by
    apply Sum.inr.inj (α:=Y)
    rw [←choose_spec (inrExists e d s.symm _),←choose_spec (inrExists d e s x),betweenInv d e s]
  right x := by
    apply Sum.inr.inj (α:=Y)
    rw [←choose_spec (inrExists d e s _),←choose_spec (inrExists e d s.symm x),betweenInv e d s.symm]
  weight x := by
    have v := (sameRow d e s (Sum.inr x) (zeroI h)).2.2.1
    rw [choose_spec (inrExists d e s x)] at v
    exact v
  comm x := by
    have v := betweenComm d e s (Sum.inr x)
    change between d e (Sum.inr (D.rev x))=_ at v
    rw [choose_spec (inrExists d e s _),choose_spec (inrExists d e s x)] at v
    exact Sum.inr.inj v

theorem labelling (d e : A.Iso (deck big B D)) (s : turn d.toBij=turn e.toBij) :
    d.chain (rowLift big (inlIso d e s) (inrIso d e s))=e := by
  apply isoExt
  intro x
  change (rowLift big (inlIso d e s) (inrIso d e s)).f (d.f x)=e.f x
  have v := (sameRow d e s (d.f x).1 (d.f x).2).2.2.2
  change e.f (d.g (d.f x))=_ at v
  rw [d.left] at v
  rw [v]
  refine Prod.ext ?_ rfl
  change Sum.map _ _ (d.f x).1=_
  cases (d.f x).1 with
  | inl y => exact (choose_spec (inlExists d e s y)).symm
  | inr y => exact (choose_spec (inrExists d e s y)).symm

theorem liftInject (d : A.Iso (deck big B D)) (u v : B.Iso B × D.Iso D)
    (e : d.chain (rowLift big u.1 u.2)=d.chain (rowLift big v.1 v.2)) : u=v := by
  have t (z : Y ⊕ Z) := congrArg (fun f : A.Iso (deck big B D) => (f.f (d.g (z,zeroI h))).1) e
  have r (z : Y ⊕ Z) : Sum.map u.1.f u.2.f z=Sum.map v.1.f v.2.f z := by
    have a := t z
    change Sum.map _ _ (d.f (d.g (z,zeroI h))).1=Sum.map _ _ (d.f (d.g (z,zeroI h))).1 at a
    rw [d.right] at a
    exact a
  exact Prod.ext (isoExt (fun y => Sum.inl.inj (r (.inl y)))) (isoExt (fun z => Sum.inr.inj (r (.inr z))))
#print axioms labelling
