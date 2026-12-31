import Recover
/-! Elementary finite cardinality without an implicit enumeration. -/
namespace OPAC.Fibre
noncomputable section
open Classical
variable {X Y Z : Type} {m n k : Nat}

def Sized (X : Type) (n : Nat) := ∃ a : Enum X, a.all.length=n
theorem Sized.unique (a : Sized X n) (b : Sized X m) : n=m := by
  obtain ⟨A,rfl⟩ := a
  obtain ⟨B,rfl⟩ := b
  exact (same A B).length_eq

theorem Sized.byBij (a : Sized X n) (f : Bij X Y) : Sized Y n := by
  obtain ⟨A,rfl⟩ := a
  exact ⟨image A f,List.length_map _⟩

theorem Sized.one (x : X) (eq : ∀ y, y=x) : Sized X 1 :=
  ⟨⟨[x],by simp,fun y => by simp [eq y]⟩,rfl⟩

theorem Sized.pos (a : Sized X n) (x : X) : 0<n := by
  obtain ⟨A,rfl⟩ := a
  exact List.length_pos_of_mem (A.full x)

theorem lenPairs (l : List X) (v : List Y) :
    (pairs l (fun _ => v)).length=l.length*v.length := by
  induction l with
  | nil => simp [pairs]
  | cons x t ih =>
    unfold pairs at *
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,
      Nat.succ_mul,Nat.add_comm]

theorem Sized.prod (a : Sized X n) (b : Sized Y m) : Sized (X × Y) (n*m) := by
  obtain ⟨A,rfl⟩ := a
  obtain ⟨B,rfl⟩ := b
  exact ⟨prodEnum A B,lenPairs _ _⟩

theorem subSize (a : Enum X) (P : X → Prop) :
    Sized {x // P x} (num a P).toNat :=
  ⟨restrict a P,by rw [←restrictSize];simp⟩

def card (a : Enum X) (P : X → Prop) := (num a P).toNat
theorem cardInt (a : Enum X) (P : X → Prop) :
    (card a P:Int) = num a P := Int.toNat_of_nonneg (numPos _ _)
theorem cardZero (a : Enum X) (P : X → Prop) (z : card a P=0) (x : X) : ¬P x :=
  fun h => by have t := (subSize a P).pos ⟨x,h⟩; unfold card at z;omega
theorem cardHas (a : Enum X) (P : X → Prop) (z : 0<card a P) : ∃ x, P x := by
  obtain ⟨l,e⟩ := subSize a P
  have q : 0<l.all.length := e.symm ▸ z
  exact ⟨(l.all[0]).val,(l.all[0]).property⟩

theorem enumImage {f : X → Y} (a : Enum X) (onto : ∀ y, ∃ x, f x=y) :
    Nonempty (Enum Y) := by
  let g := fun y => choose (onto y)
  have fg (y : Y) : f (g y)=y := choose_spec (onto y)
  let p := fun x => g (f x)=x
  let u : Bij {x // p x} Y :=
    ⟨fun x => f x.val,fun y => ⟨g y,by unfold p;rw [fg]⟩,fun x => Subtype.ext x.property,fg⟩
  exact ⟨image (restrict a p) u⟩

theorem countedFibres (f : X → Y) (a : Sized Y n)
    (v : ∀ y, Sized {x // f x=y} m) : Sized X (n*m) := by
  obtain ⟨A,rfl⟩ := a
  let b := fun y => choose (v y)
  let L := fun y => (b y).all.map (fun x => x.val)
  have e (y : Y) : (L y).length=m := (List.length_map _).trans (choose_spec (v y))
  have mem (x : X) (y : Y) : x ∈ L y ↔ f x=y := by
    constructor
    · intro t
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp t
      exact w.property
    · intro h
      exact List.mem_map.mpr ⟨⟨_,h⟩,(b y).full _,rfl⟩
  have ok (l : List Y) (d : l.Nodup) :
      (l.flatMap L).Nodup ∧ (l.flatMap L).length=l.length*m := by
    induction l with
    | nil => simp
    | cons y t ih =>
      obtain ⟨ne,nd⟩ := List.nodup_cons.mp d
      obtain ⟨u,w⟩ := ih nd
      rw [List.flatMap_cons,List.nodup_append,List.length_append,e,w,List.length_cons,
        Nat.succ_mul,Nat.add_comm]
      refine ⟨⟨ndmap (b y).nodup (fun _ _ h => Subtype.ext h),u,?_⟩,rfl⟩
      rintro x hx _ ht rfl
      obtain ⟨z,hz,j⟩ := List.mem_flatMap.mp ht
      have := ((mem _ _).mp hx).symm.trans ((mem _ _).mp j)
      exact ne (this.symm ▸ hz)
  obtain ⟨d,w⟩ := ok _ A.nodup
  exact ⟨⟨_,d,fun x => List.mem_flatMap.mpr ⟨f x,A.full _,(mem _ _).mpr rfl⟩⟩,w⟩

theorem quotientSize {f : X → Y} (a : Sized X n) (hm : 0<m)
    (v : ∀ y, Sized {x // f x=y} m) : Sized Y (n/m) := by
  have onto (y : Y) : ∃ x, f x=y := by
    obtain ⟨b,h⟩ := v y
    have : 0<b.all.length := by omega
    exact ⟨b.all[0].val,b.all[0].property⟩
  obtain ⟨A,hA⟩ := a
  obtain ⟨B⟩ := enumImage A onto
  have t : Sized Y B.all.length := ⟨B,rfl⟩
  have s := (countedFibres f t v).unique (show Sized X n from ⟨A,hA⟩)
  rwa [← Nat.eq_div_of_mul_eq_left (Nat.ne_of_gt hm) s]

def fac : Nat → Nat
| 0 => 1
| n+1 => (n+1)*fac n

theorem facPos (n : Nat) : 0 < fac n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos _) ih

theorem bijExt {u v : Bij X Y} (e : ∀ x, u.f x=v.f x) : u=v := by
  have d : u.g=v.g := by
    funext y
    apply inject u
    rw [u.right,e,v.right]
  have w := funext e
  cases u;cases v;congr

theorem isoExt {A : World X} {B : World Y} {u v : A.Iso B} (e : ∀ x, u.f x=v.f x) : u=v := by
  have := bijExt (u:=u.toBij) (v:=v.toBij) e
  cases u;cases v;congr
#print axioms quotientSize
end
end OPAC.Fibre
