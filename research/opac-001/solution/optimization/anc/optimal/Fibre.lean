import Std
/-! Finite sets with integer weights and a given reflection.
Everything is parametrised by an exhaustive, duplicate-free enumeration.
There is no ordering assumption on that enumeration. -/
namespace OPAC.Fibre
noncomputable section
open Classical
set_option linter.unusedSectionVars false
variable {X Y Z : Type}

structure Enum (X : Type) where
  all : List X
  nodup : all.Nodup
  full : ∀ x, x ∈ all

structure Bij (X Y : Type) where
  f : X → Y
  g : Y → X
  left : ∀ x, g (f x) = x
  right : ∀ y, f (g y) = y

def Bij.symm (u : Bij X Y) : Bij Y X := ⟨u.g,u.f,u.right,u.left⟩
def Bij.trans (u : Bij X Y) (v : Bij Y Z) : Bij X Z :=
  ⟨fun x => v.f (u.f x), fun z => u.g (v.g z),
   by intro; rw [v.left,u.left], by intro; rw [u.right,v.right]⟩

def total (l : List X) (w : X → Int) := (l.map w).sum
def ind (P : Prop) : Int := if P then 1 else 0
@[simp] theorem yes {P : Prop} (h : P) : ind P = 1 := ite_eq_left h
@[simp] theorem no {P : Prop} (h : ¬P) : ind P = 0 := ite_eq_right h
@[simp] theorem empty (w : X → Int) : total [] w = 0 := rfl
@[simp] theorem step (x : X) (xs : List X) (w : X → Int) :
    total (x::xs) w = w x + total xs w := by simp [total]
theorem totalAdd (l : List X) (f g : X → Int) :
    total l (fun a => f a + g a) = total l f + total l g := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [step,ih]; omega
theorem totalSub (l : List X) (f g : X → Int) :
    total l (fun a => f a - g a) = total l f - total l g := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [step,ih]; omega
theorem totalConst (l : List X) (c : Int) : total l (fun _ => c) = (l.length:Int)*c := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [step,ih,List.length_cons,Int.natCast_succ,Int.add_mul, Int.one_mul]; omega
theorem byTerms (l : List X) {f g : X → Int} (h : ∀ x ∈ l, f x = g x) :
    total l f = total l g := congrArg List.sum (List.map_congr_left h)
theorem totalLE (l : List X) {f g : X → Int} (h : ∀ x, f x ≤ g x) :
    total l f ≤ total l g := by
  induction l with
  | nil => simp
  | cons x l ih => simpa only [step] using Int.add_le_add (h x) ih
theorem totalMap (l : List X) (f : X → Y) (g : Y → Int) :
    total (l.map f) g = total l (fun x => g (f x)) := by simp [total,Function.comp_def]
theorem totalSwap (l : List X) (k : List Y) (f : X → Y → Int) :
    total l (fun x => total k (f x)) = total k (fun y => total l (fun x => f x y)) := by
  induction l with
  | nil => simp [totalConst]
  | cons x l ih => simp only [step,ih,totalAdd]
theorem ndmap {l : List X} (d : l.Nodup) {f : X → Y} (h : ∀ x y, f x = f y → x=y) :
    (l.map f).Nodup := List.Pairwise.map _ (fun x y ne eq => ne (h x y eq)) d
theorem same (a b : Enum X) : a.all.Perm b.all := by
  rw [List.perm_iff_count]
  intro x
  rw [a.nodup.count,b.nodup.count,ite_eq_left (a.full _),ite_eq_left (b.full _)]
def image (a : Enum X) (u : Bij X Y) : Enum Y where
  all := a.all.map u.f
  nodup := ndmap a.nodup fun x y e => by
    simpa only [u.left] using congrArg u.g e
  full y := List.mem_map.mpr ⟨u.g y,a.full _,u.right y⟩
theorem permSum {l k : List Int} (p : l.Perm k) : l.sum=k.sum := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp only [List.sum_cons];omega
  | trans _ _ a b => exact a.trans b
theorem changeVar (a : Enum X) (b : Enum Y) (u : Bij X Y) (f : Y → Int) :
    total b.all f = total a.all (fun x => f (u.f x)) := by
  rw [← totalMap a.all u.f f]
  exact permSum ((same b (image a u)).map f)

def num (a : Enum X) (P : X → Prop) : Int := total a.all fun x => ind (P x)
theorem numLen (a : Enum X) (P : X → Prop) :
    num a P = ((a.all.filter (fun x => decide (P x))).length : Int) := by
  unfold num
  generalize a.all = l
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [step,ih,List.filter_cons]
    by_cases h : P x <;> simp [h] <;> omega
theorem numPos (a : Enum X) (P : X → Prop) : 0 ≤ num a P := by rw [numLen];omega
theorem numOne (a : Enum X) (y : X) : num a (fun x => x=y) = 1 := by
  have e := a.nodup.count (a:=y)
  rw [ite_eq_left (a.full y),List.count_eq_length_filter] at e
  rw [numLen]
  have h : (fun x : X => decide (x=y)) = (fun x => x == y) := by
    funext x;apply Bool.eq_iff_iff.mpr;simp
  rw [h,e]; rfl

def fibre (a : Enum X) (w : X → Z) (z : Z) := a.all.filter (fun x => decide (w x=z))
theorem memFibre (a : Enum X) (w : X → Z) (x : X) (z : Z) :
    x ∈ fibre a w z ↔ w x=z := by simp [fibre,a.full]
theorem ndFibre (a : Enum X) (w : X → Z) (z : Z) :
    (fibre a w z).Nodup := a.nodup.filter _
theorem idxIn (a : Enum X) (w : X → Z) (x : X) :
    (fibre a w (w x)).idxOf x < (fibre a w (w x)).length :=
  List.idxOf_lt_length_iff.mpr ((memFibre a w _ _).mpr rfl)

variable (a : Enum X) (b : Enum Y) (w : X → Z) (v : Y → Z)
def DistEq := ∀ z, num a (w · = z) = num b (v · = z)
theorem lenEq (e : DistEq a b w v) (z : Z) :
    (fibre a w z).length = (fibre b v z).length := by
  have h := e z
  rw [numLen,numLen] at h
  exact Int.ofNat_inj.mp h

def matchAt (e : DistEq a b w v) (x : X) : Y :=
  (fibre b v (w x))[(fibre a w (w x)).idxOf x]'(by rw [←lenEq a b w v e]; exact idxIn a w x)
theorem matchWeight (e : DistEq a b w v) (x : X) : v (matchAt a b w v e x) = w x :=
  (memFibre b v _ _).mp (List.getElem_mem _)
theorem matchBack (e : DistEq a b w v) (d : DistEq b a v w) (x : X) :
    matchAt b a v w d (matchAt a b w v e x) = x := by
  have back (y : Y) (z : Z) (h : v y=z) (t : (fibre b v z).idxOf y < (fibre a w z).length) :
      matchAt b a v w d y = (fibre a w z)[(fibre b v z).idxOf y] := by subst z;rfl
  have h := matchWeight a b w v e x
  have q : (fibre b v (w x)).idxOf (matchAt a b w v e x) = (fibre a w (w x)).idxOf x :=
    (ndFibre b v _).idxOf_getElem _ _
  rw [back _ _ h (by rw [q];exact idxIn a w x)]
  simpa only [q] using (List.getElem_idxOf (idxIn a w x))
def fit (e : DistEq a b w v) : Bij X Y :=
  ⟨matchAt a b w v e,matchAt b a v w (fun z => (e z).symm),
    matchBack a b w v e _,matchBack b a v w _ e⟩


structure World (X : Type) extends Enum X where
  wt : X → Int
  rev : X → X
  inv : ∀ x, rev (rev x) = x
  flip : ∀ x, wt (rev x) = -wt x

namespace World
variable (A : World X) (B : World Y)
def n (m : Int) := num A.toEnum fun x => A.wt x=m
def s := num A.toEnum fun x => A.rev x=x
def refl : Bij X X := ⟨A.rev,A.rev,A.inv,A.inv⟩
theorem evenN (m : Int) : A.n (-m)=A.n m := by
  unfold n num
  rw [changeVar A.toEnum A.toEnum A.refl]
  apply byTerms
  intro x _
  change ind (A.wt (A.rev x) = -m) = _
  rw [A.flip,Int.neg_inj]
theorem fixedZero {x : X} (h : A.rev x=x) : A.wt x=0 := by
  have q := A.flip x
  rw [h] at q
  omega
theorem capacity : A.s ≤ A.n 0 := by
  apply totalLE
  intro x
  by_cases h : A.rev x=x
  · rw [yes h,yes (A.fixedZero h)];omega
  · rw [no h];unfold ind;split <;> omega

def first (x : X) : Prop :=
  A.wt x > 0 ∨ (A.wt x=0 ∧ A.all.idxOf x ≤ A.all.idxOf (A.rev x))
theorem firstFix {x : X} (h : A.rev x=x) : A.first x :=
  Or.inr ⟨A.fixedZero h,by rw [h]; exact Nat.le_refl _⟩
theorem firstNeg {x : X} (h : A.rev x≠x) : A.first (A.rev x) ↔ ¬ A.first x := by
  have t : A.all.idxOf (A.rev x) ≠ A.all.idxOf x := by
    intro e
    apply h
    have u := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (A.full (A.rev x)))
    have v := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (A.full x))
    exact u.symm.trans ((A.nodup.getElem_inj.mpr e).trans v)
  unfold first
  rw [A.inv,A.flip]
  omega

def tag (x : X) : Option (Int × Bool) :=
  if A.rev x=x then none else some (A.wt x,decide (A.first x))
theorem split0 (d : Bool) :
    num A.toEnum (A.tag · = some (0,d)) + num A.toEnum (A.tag · = some (0,d)) =
      A.n 0 - A.s := by
  let f := fun x => ind (A.tag x = some (0,d))
  change total A.all f + total A.all f = total A.all _ - total A.all _
  conv => lhs; rhs; rw [changeVar A.toEnum A.toEnum A.refl f]
  rw [←totalAdd,←totalSub]
  apply byTerms
  intro x _
  change ind (A.tag x = some (0,d)) + ind (A.tag (A.rev x) = some (0,d)) =
      ind (A.wt x=0) - ind (A.rev x=x)
  by_cases e : A.rev x = x
  · rw [e];simp [tag,e,A.fixedZero e,ind]
  have g := A.firstNeg e
  have k : x ≠ A.rev x := Ne.symm e
  by_cases hv : A.wt x=0
  · cases d <;> by_cases ha : A.first x <;> simp [ind,tag,A.inv,A.flip,e,k,hv,g,ha]
  · simp [ind,tag,A.inv,A.flip,e,k,hv]
theorem away (m : Int) (h : m ≠ 0) (d : Bool) :
    num A.toEnum (A.tag · = some (m,d)) =
      if decide (m>0) = d then A.n m else 0 := by
  have E (x : X) : (A.tag x = some (m,d)) ↔ A.wt x=m ∧ decide (m>0)=d := by
    by_cases u : A.rev x=x
    · simp [tag,u,A.fixedZero u,Ne.symm h]
    by_cases hw : A.wt x=m
    · simp [tag,u,first,hw,h]
    · simp [tag,u,hw]
  unfold n num
  split
  next e => apply byTerms;intro x _;simp [E,e]
  next e =>
    rw [show (0:Int)=total A.all (fun _=>0) by simp [totalConst]]
    apply byTerms;intro x _;simp [E,e,ind]
theorem distribution (wts : A.n=B.n) (fixed : A.s=B.s) :
    DistEq A.toEnum B.toEnum A.tag B.tag := by
  intro z
  cases z with
  | none =>
    have u {T : Type} (C : World T) : num C.toEnum (C.tag · = none) = C.s := by
      apply byTerms
      intro x _
      by_cases h : C.rev x=x <;> simp [tag,h,ind]
    rw [u,u,fixed]
  | some z =>
    obtain ⟨m,d⟩ := z
    by_cases h : m=0
    · subst m
      have e := A.split0 d
      have f := B.split0 d
      rw [wts,fixed] at e
      omega
    · rw [A.away _ h,B.away _ h,wts]


theorem totalParity : (A.all.length : Int) % 2 = A.s % 2 := by
  let p := fun x => ind (A.first x)
  have t := changeVar A.toEnum A.toEnum A.refl p
  have u : total A.all (fun x => p x + p (A.refl.f x)) =
           total A.all (fun x => 1 + ind (A.rev x=x)) := by
    apply byTerms
    intro x _
    change p x + p (A.rev x) = _
    by_cases e : A.rev x=x
    · rw [e]
      simp [p,A.firstFix e]
    · have g := A.firstNeg e
      by_cases h : A.first x <;> simp [p,ind,e,h,g]
  rw [totalAdd,totalAdd,totalConst,Int.mul_one,←t] at u
  change _ = (total A.all (fun x => ind (A.rev x=x))) % 2
  omega

structure Iso extends Bij X Y where
  weight : ∀ x, B.wt (f x)=A.wt x
  comm : ∀ x, f (A.rev x)=B.rev (f x)

theorem tagData (x : X) (y : Y) (h : A.tag x=B.tag y) :
    B.wt y=A.wt x ∧ (B.first y ↔ A.first x) ∧ (B.rev y=y ↔ A.rev x=x) := by
  by_cases e : A.rev x=x <;> by_cases g : B.rev y=y
  · simp [A.firstFix e,B.firstFix g,A.fixedZero e,B.fixedZero g,e,g]
  · simp [tag,e,g] at h
  · simp [tag,e,g] at h
  · simp [tag,e,g] at h
    exact ⟨h.1.symm,by simpa using h.2.symm,by simp [g,e]⟩

def mirror (f : X → Y) (x : X) := if A.first x then f x else B.rev (f (A.rev x))
theorem mirrorLeft (u : Bij X Y) (t : ∀ x, A.tag x=B.tag (u.f x)) (x : X) :
    mirror B A u.g (mirror A B u.f x)=x := by
  by_cases h : A.first x
  · have e := (tagData A B x _ (t x)).2.1.mpr h
    simp only [mirror,ite_eq_left h,ite_eq_left e,u.left]
  · have e := A.firstNeg (x:=x) (fun z => h (A.firstFix z))
    obtain ⟨_,g,q⟩ := tagData A B (A.rev x) _ (t (A.rev x))
    have v := g.mpr (e.mpr h)
    have w : B.rev (u.f (A.rev x)) ≠ u.f (A.rev x) := by
      intro j
      have a := q.mp j
      rw [A.inv] at a
      exact h (A.firstFix a.symm)
    have k : ¬B.first (B.rev (u.f (A.rev x))) := fun b => (B.firstNeg w).mp b v
    simp only [mirror,ite_eq_right h,ite_eq_right k,B.inv,u.left,A.inv]
def isoOfData (u : Bij X Y) (t : ∀ x, A.tag x=B.tag (u.f x)) : Iso A B where
  f := A.mirror B u.f
  g := B.mirror A u.g
  left := mirrorLeft A B u t
  right := mirrorLeft B A u.symm (fun y => by
    change B.tag y = A.tag (u.g y)
    rw [t,u.right])
  weight x := by
    unfold mirror
    split
    · exact (tagData A B x _ (t x)).1
    · rw [B.flip,(tagData A B _ _ (t (A.rev x))).1,A.flip,Int.neg_neg]
  comm x := by
    by_cases h : A.rev x=x
    · have g := (tagData A B _ _ (t x)).2.2.mpr h
      simp only [h,mirror, ite_eq_left (A.firstFix h),g]
    · by_cases k : A.first x
      · have v : ¬A.first (A.rev x) := fun c => (A.firstNeg h).mp c k
        simp only [mirror,ite_eq_right v,ite_eq_left k,A.inv]
      · have v := (A.firstNeg h).mpr k
        simp only [mirror,ite_eq_left v,ite_eq_right k,B.inv]

def classify (weights : A.n=B.n) (fixed : A.s=B.s) : Iso A B :=
  isoOfData A B (fit _ _ _ _ (distribution A B weights fixed))
    (fun x => (matchWeight _ _ _ _ (distribution A B weights fixed) x).symm)

theorem Iso.invariants (f : Iso A B) : A.n=B.n ∧ A.s=B.s := by
  constructor
  · funext i
    unfold n num
    rw [changeVar A.toEnum B.toEnum f.toBij]
    exact byTerms _ fun x _ => by simp only [f.weight]
  · unfold s num
    rw [changeVar A.toEnum B.toEnum f.toBij]
    apply byTerms
    intro x _
    have e : (B.rev (f.f x) = f.f x) ↔ (A.rev x=x) := by
      rw [←f.comm]
      exact ⟨fun c => by simpa only [f.left] using congrArg f.g c, fun c => by rw [c]⟩
    simp only [e]
theorem classification : Nonempty (Iso A B) ↔ A.n=B.n ∧ A.s=B.s :=
  ⟨fun ⟨u⟩ => Iso.invariants A B u,fun ⟨h,k⟩ => ⟨classify A B h k⟩⟩
#print axioms classification
end World
end
end OPAC.Fibre

