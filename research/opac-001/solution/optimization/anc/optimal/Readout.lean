import IsoCount
namespace OPAC.Fibre
noncomputable section
open Classical
variable {X Y Z : Type} {A : World X} {B : World Y} {D : World Z} {h : Nat} {b : Int} {r : Bool}

structure Maps (r : Bool) (A : World X) (B : World Y) extends Bij X Y where
  weight : ∀ x, B.wt (f x)=A.wt x
  comm : r=true → ∀ x, f (A.rev x) = B.rev (f x)
theorem mapsExt {u v : Maps r A B} (e : ∀ x, u.f x=v.f x) : u=v := by
  have := bijExt (u:=u.toBij) (v:=v.toBij) e
  cases u;cases v;congr

def ident (A : World X) (r : Bool) : Maps r A A :=
  ⟨⟨id,id,fun _=>rfl,fun _=>rfl⟩,fun _=>rfl,fun _ _=>rfl⟩
def backMaps (d : Maps r A B) : Maps r B A where
  toBij := d.toBij.symm
  weight y := by change A.wt (d.g y)=_;rw [←d.weight,d.right]
  comm e y := by
    apply inject d.toBij
    change d.f (d.g _) = d.f (A.rev (d.g y))
    rw [d.comm e,d.right,d.right]
def order (r : Bool) (A : World X) (n : Nat) :=
  if r then reflected A n else allFact A (span n)
theorem mapSize (d : Maps r A B) {n : Nat} (l : limit A.n n) :
    Sized (Maps r A B) (order r A n) := by
  cases r with
  | true =>
    let v : Bij (A.Iso B) (Maps true A B) :=
      ⟨fun x => ⟨x.toBij,x.weight,fun _ => x.comm⟩,fun x => ⟨x.toBij,x.weight,x.comm rfl⟩,
       fun _ => rfl,fun _ => rfl⟩
    exact (countIso ⟨d.toBij,d.weight,d.comm rfl⟩ l).byBij v
  | false =>
    let v : Bij (plain A B) (Maps false A B) :=
      ⟨fun x => ⟨x.val,x.property,by simp⟩,fun x => ⟨x.toBij,x.weight⟩,fun _ => rfl,fun _ => rfl⟩
    exact (countPlain ⟨d.toBij,d.weight⟩ l).byBij v

abbrev Rotations (r : Bool) (A : World X) (h : Nat) (b : Int) :=
  {u : Bij X X // Short A h b u ∧ (∀ x k, run u.f x k=x ↔ k%(2*h+1)=0) ∧
    (r=true → ∀ x, u.f (A.rev x) = A.rev (u.g x))}
def assign (d : Maps r A (slots B h b)) : Rotations r A h b :=
  ⟨turn d.toBij,shortTurn (B:=B) d.toBij d.weight,exactPeriod d.toBij,fun e =>
    (turnLaws (A:=A) (B:=B) (h:=h) (b:=b) ⟨d.toBij,d.weight,d.comm e⟩).2.2⟩
variable (u : Rotations r A h b)
theorem fullLaws (e : r=true) : Laws A h b u.val :=
  ⟨u.property.1,u.property.2.1,u.property.2.2 e⟩
theorem fullPeriod : Closes h u.val := fun _ => (u.property.2.1 _ _).mpr (Nat.mod_self _)
abbrev Points (u : Rotations r A h b) := Top A b u.val
def headWt (x : Points u) := A.wt x.val - h*b

structure Labels (B : World Y) extends Bij Y (Points u) where
  wt : ∀ y, headWt u (f y)=B.wt y
  link : ∀ e : r=true, ∀ y, f (B.rev y)=mate (fullLaws u e) (f y)

theorem labsExt {v w : Labels u B} (e : ∀ x, v.f x=w.f x) : v=w := by
  have := bijExt (u:=v.toBij) (v:=w.toBij) e
  cases v;cases w;congr
def relabel (v : Labels u B) : Bij (Maps r B B) (Labels u B) where
  f t := ⟨t.toBij.trans v.toBij,fun y => (v.wt _).trans (t.weight y),fun e y => by
    change v.f (t.f (B.rev y)) = _
    rw [t.comm e,v.link e];rfl⟩
  g w := ⟨w.toBij.trans v.toBij.symm,fun y => by
    change B.wt (v.g (w.f y))=B.wt y
    rw [←v.wt,v.right,w.wt],fun e y => by
    apply inject v.toBij
    change v.f (v.g (w.f (B.rev y)))=v.f (B.rev (v.g (w.f y)))
    rw [v.link e,v.right,v.right,w.link e]⟩
  left t := mapsExt fun y => v.left _
  right w := labsExt u fun y => v.right _

def finalIdx (h : Nat) : Idx h := ⟨2*h,Nat.lt_succ_self _⟩
theorem atTop (pb : 0<b) (d : Maps r A (slots B h b)) (eq : assign d=u)
    (x : X) : isDrop A b u.val x ↔ (d.f x).2=finalIdx h := by
  subst u
  change A.wt ((turn d.toBij).f x) ≠ A.wt x+b ↔ _
  rw [←d.weight,←d.weight x,turnF]
  change B.wt (d.f x).1+shift h b (next (d.f x).2).val ≠
    B.wt (d.f x).1+shift h b (d.f x).2.val+b ↔ _
  rw [Subtype.ext_iff]
  have t := widthPos h pb
  by_cases e : (d.f x).2.val=2*h
  · simp only [next,finalIdx,e,ite_true,shift,Int.natCast_mul,Int.natCast_zero,
      show ((2:Nat):Int)=2 from rfl,Int.sub_mul,Int.zero_mul]
    simp only [width,Int.add_mul,Int.one_mul] at t
    rw [iff_true]
    omega
  · simp only [next,finalIdx,ite_eq_right e,shift,Int.natCast_succ,Int.sub_mul,
      Int.add_mul,Int.one_mul]
    omega
def readTop (pb : 0<b) (d : Maps r A (slots B h b)) (eq : assign d=u) :
    Bij Y (Points u) :=
  fromUnique (fun y => ⟨d.g (y,finalIdx h),(atTop u pb d eq _).mpr (by rw [d.right])⟩)
    (fun y z a => by
      have t := congrArg d.f (congrArg Subtype.val a)
      simp only [d.right,Prod.mk.injEq] at t;exact t.1)
    (fun x => ⟨(d.f x.val).1,Subtype.ext (by
      have t := (atTop u pb d eq x.val).mp x.property
      change d.g ((d.f x.val).1, finalIdx h) = x.val
      rw [←t];exact d.left _)⟩)
theorem unroll (d : Maps r A (slots B h b)) (eq : assign d=u) (y : Y) (i : Idx h) :
    readRow u.val (d.g (y,finalIdx h)) i.val = d.g (y,i) := by
  subst u
  change readRow (turn d.toBij) _ _=_
  apply inject d.toBij; rw [d.right,readEq]
  obtain ⟨a,c⟩ := turnIndex d.toBij (d.g (y,finalIdx h)) (i.val+1)
  rw [d.right] at a c
  refine Prod.ext a ?_;apply Subtype.ext
  rw [c];change (2*h+(i.val+1))%(2*h+1)=i.val
  rw [show 2*h+(i.val+1)=i.val+(2*h+1) by omega,Nat.add_mod_right,Nat.mod_eq_of_lt i.property]

def extract (pb : 0<b) (d : Maps r A (slots B h b)) (eq : assign d=u) : Labels u B where
  toBij := readTop u pb d eq
  wt y := by
    change A.wt (d.g (y,finalIdx h))-h*b=_
    rw [←d.weight,d.right]
    change B.wt y+shift h b (2*h)-h*b=B.wt y
    simp only [shift,Int.natCast_mul,show ((2:Nat):Int)=2 from rfl,Int.sub_mul,Int.mul_assoc]
    omega
  link e y := by
    apply Subtype.ext
    change d.g (B.rev y,finalIdx h)=A.rev (u.val.f (d.g (y,finalIdx h)))
    let i : Idx h := ⟨0,by omega⟩
    have t : u.val.f (d.g (y,finalIdx h)) = d.g (y,i) := unroll u d eq y i
    rw [t]
    apply inject d.toBij
    rw [d.right,d.comm e,d.right]
    exact Prod.ext rfl (Subtype.ext (by simp [slots,backwards,i,finalIdx]))

def onFirst (v : Bij X Y) (Z : Type) : Bij (X × Z) (Y × Z) :=
  ⟨fun p => (v.f p.1,p.2),fun p => (v.g p.1,p.2),
   fun _ => Prod.ext (v.left _) rfl,fun _ => Prod.ext (v.right _) rfl⟩
def lay (pb : 0<b) (v : Labels u B) : Maps r (slots B h b) A where
  toBij := (onFirst v.toBij (Idx h)).trans (rows pb u.property.1 (fullPeriod u))
  weight p := by
    change A.wt (readRow u.val (v.f p.1).val p.2.val) =
      B.wt p.1+shift h b p.2.val
    rw [rowWeight pb u.property.1 (fullPeriod u) (v.f p.1) _ (Nat.le_of_lt_succ p.2.property),←v.wt]
    simp only [headWt,shift,Int.sub_mul,Int.mul_assoc];omega
  comm e p := by
    change readRow u.val (v.f (B.rev p.1)).val (backwards p.2).val =
      A.rev (readRow u.val (v.f p.1).val p.2.val)
    rw [v.link e,readRev (fullLaws u e) _ _ (Nat.le_of_lt_succ (backwards p.2).property)]
    rw [show 2*h-(backwards p.2).val=p.2.val by unfold backwards;have := p.2.property;dsimp;omega]

theorem layAction (pb : 0<b) (v : Labels u B) : assign (backMaps (lay u pb v))=u := by
  apply Subtype.ext;apply bijExt;intro x
  let d := lay u pb v
  change d.f ((d.g x).1,next (d.g x).2)=u.val.f x
  change readRow u.val (v.f (d.g x).1).val (next (d.g x).2).val=_
  rw [readNext (fullPeriod u)]
  exact congrArg u.val.f (d.right x)

def actionFibre (pb : 0<b) (B : World Y) :
    Bij (Labels u B) {d : Maps r A (slots B h b) // assign d=u} where
  f v := ⟨backMaps (lay u pb v),layAction u pb v⟩
  g d := extract u pb d.val d.property
  left v := by
    apply labsExt
    intro y
    exact Subtype.ext (last (fullPeriod u) (v.f y).val)
  right d := by
    apply Subtype.ext
    apply mapsExt
    intro x
    let v := extract u pb d.val d.property
    let l := lay u pb v
    change l.g x=d.val.f x
    apply inject l.toBij
    rw [l.right]
    have t := unroll u d.val d.property (d.val.f x).1 (d.val.f x).2
    exact (d.val.left x).symm.trans t.symm

#print axioms actionFibre

theorem subNum (a : Enum X) (P Q : X → Prop) :
    num (restrict a P) (fun x => Q x.val)=num a (fun x => Q x ∧ P x) := by
  let f : Bij {x : {x // P x} // Q x.val} {x // Q x ∧ P x} :=
    ⟨fun x => ⟨x.val.val,x.property,x.val.property⟩,
     fun x => ⟨⟨x.val,x.property.2⟩,x.property.1⟩,fun _ => rfl,fun _ => rfl⟩
  have t := ((subSize (restrict a P) (fun x => Q x.val)).byBij f).unique
    (subSize a (fun x => Q x ∧ P x))
  have := numPos (restrict a P) (fun x => Q x.val)
  have := numPos a (fun x => Q x ∧ P x)
  omega

theorem labelsExist (pb : 0<b) (eq : A.n=expand h b B.n)
    (fix : r=true → A.s=B.s) : Nonempty (Labels u B) := by
  by_cases e : r=true
  · let w := fullLaws u e
    let d := (recover pb w).back
    obtain ⟨a,t⟩ := layoutData d
    have v := World.classify B (orbitWorld w)
      (expandInjective pb (bounded B) (bounded _) (eq.symm.trans a)) ((fix e).symm.trans t)
    exact ⟨⟨v.toBij,v.weight,fun _ => v.comm⟩⟩
  · let E : Enum (Points u) := restrict A.toEnum _
    have t : DistEq B.toEnum E B.wt (headWt u) := by
      intro m
      have d := congrFun (dropValue u.property.1 pb (bounded B) eq) (m+h*b)
      simp only [Int.add_sub_cancel] at d
      change B.n m=_
      rw [←d]
      change _=num (restrict A.toEnum (isDrop A b u.val)) (fun x => A.wt x.val-h*b=m)
      rw [subNum A.toEnum _ (fun x => A.wt x-h*b=m)]
      apply byTerms;intro x _
      simp only [Int.sub_eq_iff_eq_add]
    exact ⟨⟨fit _ _ _ _ t,matchWeight _ _ _ _ t,fun er => False.elim (e er)⟩⟩

theorem assignments (r : Bool) (eq : A.n=expand h b B.n) (fix : r=true → A.s=B.s) :
    Nonempty (Maps r A (slots B h b)) := by
  have d : A.n=(slots B h b).n := by rw [slotsHist,eq]
  by_cases e : r=true
  · let v := World.classify A (slots B h b) d (by rw [slotsFixed,fix e])
    exact ⟨⟨v.toBij,v.weight,fun _ => v.comm⟩⟩
  · have t : DistEq A.toEnum (slots B h b).toEnum A.wt (slots B h b).wt := fun m => congrFun d m
    exact ⟨⟨fit _ _ _ _ t,matchWeight _ _ _ _ t,fun er => False.elim (e er)⟩⟩

theorem intervalEnumeration (r : Bool) (pb : 0<b) (eq : A.n=expand h b B.n)
    (fix : r=true → A.s=B.s) {n m : Nat} (a : limit A.n n) (c : limit B.n m) :
    Sized (Rotations r A h b) (order r A n / order r B m) := by
  obtain ⟨d⟩ := assignments r eq fix
  have z := mapSize (ident B r) c
  refine quotientSize (f:=assign) (mapSize d a) (z.pos (ident _ _)) ?_
  intro v
  obtain ⟨l⟩ := labelsExist v pb eq fix
  exact (z.byBij (relabel v l)).byBij (actionFibre _ pb _)

#print axioms intervalEnumeration
end
end OPAC.Fibre
