import Sizes
/-! Count a group by fixing one more point of a given weight. -/
namespace OPAC.Fibre
noncomputable section
open Classical
variable {X Y : Type}

/-- An unreflected statistic uses the identity for both j and sigma. -/
structure Frame (X : Type) extends Enum X where
  w : X → Int
  j : X → X
  sigma : Int → Int
  inv : ∀ x, j (j x)=x
  sign : ∀ x, w (j x)=sigma (w x)

namespace Frame
variable (A : Frame X) (P : X → Prop)
def key (x : X) := (A.w x, decide (A.j x=x))
def Stable := ∀ x, P (A.j x) ↔ P x
def Aut := {u : Bij X X // (∀ x, A.w (u.f x)=A.w x) ∧
    (∀ x, u.f (A.j x)=A.j (u.f x)) ∧ (∀ x, ¬ P x → u.f x=x)}
def idAut : A.Aut P := ⟨⟨id,id,fun _=>rfl,fun _=>rfl⟩,fun _=>rfl,fun _=>rfl,fun _ _=>rfl⟩
def compose (u v : A.Aut P) : A.Aut P :=
  ⟨u.val.trans v.val,fun x => (v.property.1 _).trans (u.property.1 x),
   fun x => by change v.val.f (u.val.f (A.j x))=_;rw [u.property.2.1,v.property.2.1];rfl,
   fun x e => by change v.val.f (u.val.f x)=x;rw [u.property.2.2 _ e,v.property.2.2 _ e]⟩
theorem carry (u : A.Aut P) (x : X) (h : P x) :
    P (u.val.f x) ∧ A.key (u.val.f x)=A.key x := by
  constructor
  · apply byContradiction
    intro k
    have d := inject u.val (u.property.2.2 _ k)
    exact k (d.symm ▸ h)
  · have e : A.j (u.val.f x)=u.val.f x ↔ A.j x=x :=
      ⟨fun q => inject u.val ((u.property.2.1 _).trans q),
       fun q => by rw [←u.property.2.1,q]⟩
    simp only [key,u.property.1,e]

def exch (x y z : X) : X :=
  if z=x then y else if z=y then x else if z=A.j x then A.j y else if z=A.j y then A.j x else z

set_option maxHeartbeats 600000 in
theorem exchData (x y : X) (eq : A.key x=A.key y) (st : A.Stable P)
    (p : P x) (q : P y) (z : X) :
    A.exch x y (A.exch x y z)=z ∧ A.w (A.exch x y z)=A.w z ∧
    A.exch x y (A.j z)=A.j (A.exch x y z) ∧ (¬P z → A.exch x y z=z) := by
  simp only [key,Prod.mk.injEq,decide_eq_decide] at eq
  have i := A.inv x
  have j := A.inv y
  have k := A.inv z
  have e := A.sign x
  have f := A.sign y
  have a := (st x).mpr p
  have b := (st y).mpr q
  unfold exch
  grind

def swap (x y : X) (eq : A.key x=A.key y) (st : A.Stable P) (p : P x) (q : P y) : A.Aut P :=
  let d := A.exchData P x y eq st p q
  ⟨⟨A.exch x y,A.exch x y,fun z => (d z).1,fun z => (d z).1⟩,
    fun z => (d z).2.1,fun z => (d z).2.2.1,fun z => (d z).2.2.2⟩

def unpin (x : X) := fun z => P z ∧ z ≠ x ∧ z ≠ A.j x
def free (k : Int × Bool) (x : X) := P x ∧ A.key x=k
def eraseKey (k : Int × Bool) (x : X) := P x ∧ A.key x≠k ∧ A.key (A.j x)≠k

theorem unpinStable (x : X) (st : A.Stable P) : A.Stable (A.unpin P x) := by
  intro z
  have := A.inv z
  have := A.inv x
  unfold unpin;rw [st];grind

def pin (x : X) (u : A.Aut P) (fix : u.val.f x=x) : A.Aut (A.unpin P x) :=
  ⟨u.val,u.property.1,u.property.2.1,fun z e => by
    have := u.property.2.2 z
    have t := u.property.2.1 x
    unfold unpin at e;grind⟩
def relax (x : X) (u : A.Aut (A.unpin P x)) : A.Aut P :=
  ⟨u.val,u.property.1,u.property.2.1,fun _ e =>
    u.property.2.2 _ (fun v => e v.1)⟩

def factor (x : X) (p : P x) (st : A.Stable P) :
    Bij (A.Aut P) ({z // A.free P (A.key x) z} × A.Aut (A.unpin P x)) where
  f u :=
    let y := u.val.f x
    let v := A.carry P u x p
    let t := A.swap P x y v.2.symm st p v.1
    (⟨y,v⟩,A.pin P x (A.compose P u t) (by
      change A.exch x (u.val.f x) (u.val.f x)=x
      simp [exch]))
  g w :=
    let t := A.swap P x w.1.val w.1.property.2.symm st p w.1.property.1
    A.compose P (A.relax P x w.2) t
  left u := by
    apply Subtype.ext;apply bijExt
    intro z
    have v := A.carry P u x p
    exact (A.exchData P x _ v.2.symm st p v.1 (u.val.f z)).1
  right w := by
    obtain ⟨⟨y,q,d⟩,v⟩ := w
    have e := v.property.2.2 x (fun h => h.2.1 rfl)
    have g : A.exch x y (v.val.f x)=y := by simp [e,exch]
    apply Prod.ext (Subtype.ext g)
    apply Subtype.ext;apply bijExt
    intro z
    change A.exch x (A.exch x y (v.val.f x)) (A.exch x y (v.val.f z))=v.val.f z
    rw [g];exact (A.exchData P x y d.symm st p q (v.val.f z)).1
#print axioms factor

def cost (A : Frame X) (k : Int × Bool) :=
  if k.2=false ∧ A.sigma k.1=k.1 then 2 else 1
theorem costPos (k : Int × Bool) : 0<A.cost k := by unfold cost;split <;> decide
theorem costTwo (x : X) :
    A.cost (A.key x)=2 ↔ A.j x≠x ∧ A.key (A.j x)=A.key x := by
  have q : A.j (A.j x)=A.j x ↔ A.j x=x := by rw [A.inv,eq_comm]
  simp only [cost,key,q,A.sign,Prod.mk.injEq];grind

theorem changeCard (x : X) (p : P x) (st : A.Stable P) :
    card A.toEnum (A.free P (A.key x)) =
    card A.toEnum (A.free (A.unpin P x) (A.key x))+A.cost (A.key x) := by
  have t := (st x).mpr p
  have a := numOne A.toEnum x
  have b := numOne A.toEnum (A.j x)
  have e : num A.toEnum (A.free P (A.key x)) =
      num A.toEnum (A.free (A.unpin P x) (A.key x))+A.cost (A.key x) := by
    by_cases c : A.cost (A.key x)=2
    · have v := (A.costTwo x).mp c
      rw [c,show ((2:Nat):Int) = num A.toEnum (·=x)+num A.toEnum (·=A.j x) by omega]
      unfold num
      rw [←totalAdd,←totalAdd]
      apply byTerms
      intro z _
      simp only [ind,free,unpin];grind
    · have v := mt (A.costTwo x).mpr c
      have h : A.cost (A.key x)=1 := by unfold cost at *;split <;> grind
      rw [h,show ((1:Nat):Int) = num A.toEnum (·=x) by omega]
      unfold num
      rw [←totalAdd]
      apply byTerms
      intro z _
      simp only [ind,free,unpin];grind
  rw [←cardInt,←cardInt] at e;omega

theorem countKey (st : A.Stable P) (k : Int × Bool) (r : Nat)
    (size : card A.toEnum (A.free P k) = A.cost k*r) {m : Nat}
    (rest : Sized (A.Aut (A.eraseKey P k)) m) :
    Sized (A.Aut P) (A.cost k ^ r * fac r * m) := by
  induction r generalizing P with
  | zero =>
    have z := cardZero _ _ (size.trans (Nat.mul_zero _))
    have e : A.eraseKey P k=P := by
      funext x;apply propext
      exact ⟨fun v => v.1,fun p =>
        ⟨p,fun e => z x ⟨p,e⟩,fun e => z _ ⟨(st x).mpr p,e⟩⟩⟩
    rw [e] at rest
    simpa [fac] using rest
  | succ r ih =>
    obtain ⟨x,p,hx⟩ := cardHas _ _ (size.symm ▸ Nat.mul_pos (A.costPos k) (Nat.succ_pos r) :
      0<card A.toEnum (A.free P k))
    have a := A.changeCard P x p st
    rw [hx] at a
    rw [Nat.mul_succ] at size
    have D : A.eraseKey (A.unpin P x) k=A.eraseKey P k := by
      funext y;apply propext;unfold eraseKey unpin;have := A.inv x;grind
    have B := ih _ (A.unpinStable P x st) (by omega) (D.symm ▸ rest)
    have c : Sized {z // A.free P (A.key x) z} (A.cost k*(r+1)) := by
      rw [hx,Nat.mul_succ,←size]
      exact subSize _ _
    have q := (c.prod B).byBij (A.factor P x p st).symm
    simpa only [Nat.pow_succ,fac,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using q
#print axioms countKey
end Frame
end
end OPAC.Fibre
