import Stabilise

/-! Counting weight-preserving maps with or without reflection. -/
namespace OPAC.Fibre
noncomputable section
open Classical
variable {X Y : Type}

def loose (A : World X) : Frame X :=
  ⟨A.toEnum,A.wt,id,id,fun _=>rfl,fun _=>rfl⟩
def tight (A : World X) : Frame X :=
  ⟨A.toEnum,A.wt,A.rev,Int.neg,A.inv,A.flip⟩

def twins (A : World X) := ((A.n 0 - A.s)/2).toNat
def fixed (A : World X) := A.s.toNat
def sizeAt (A : World X) (i : Int) := (A.n i).toNat

theorem twinsEq (A : World X) : A.n 0=A.s+2*twins A := by
  have := A.split0 true;have := A.capacity;unfold twins;omega
theorem fixedEq (A : World X) : (fixed A : Int)=A.s :=
  Int.toNat_of_nonneg (numPos _ _)
theorem sizeAtEq (A : World X) (i : Int) : (sizeAt A i:Int)=A.n i :=
  Int.toNat_of_nonneg (numPos _ _)

theorem lock (A : Frame X) (P : X → Prop) (eq : ∀ x, ¬P x) :
    Sized (A.Aut P) 1 := by
  apply Sized.one (A.idAut P)
  intro u
  exact Subtype.ext (bijExt fun x => u.property.2.2 x (eq x))

def zeroBand (A : World X) := fun x => A.wt x=0
def anchors (A : World X) := fun x => A.rev x=x
def band (A : World X) (n : Nat) := fun x => -(n:Int)≤A.wt x ∧ A.wt x≤n
theorem fixedCount (A : World X) : Sized ((tight A).Aut (anchors A)) (fac (fixed A)) := by
  have i (x : X) : A.rev (A.rev x)=A.rev x ↔ A.rev x=x := by rw [A.inv,eq_comm]
  have st : (tight A).Stable (anchors A) := i
  have r : (tight A).free (anchors A) (0,true)=anchors A := by
    funext x;apply propext;refine ⟨fun v=>v.1,fun e=>⟨e,?_⟩⟩
    exact Prod.ext (A.fixedZero e) (decide_eq_true e)
  have c : (tight A).cost (0,true)=1 := rfl
  have rest : Sized ((tight A).Aut ((tight A).eraseKey (anchors A) (0,true))) 1 := by
    apply lock;intro x v
    have t : (tight A).free (anchors A) (0,true) x := r.symm ▸ v.1
    exact v.2.1 t.2
  apply (show (tight A).cost (0,true)^fixed A*fac (fixed A)*1=fac (fixed A) by simp [c]) ▸
    (tight A).countKey _ st (0,true) (fixed A) _ rest
  rw [r,c,Nat.one_mul];rfl

theorem zeroCount (A : World X) :
    Sized ((tight A).Aut (zeroBand A)) (2^twins A * fac (twins A) * fac (fixed A)) := by
  have st : (tight A).Stable (zeroBand A) := by
    intro x;change A.wt (A.rev x)=0 ↔ A.wt x=0;rw [A.flip,Int.neg_eq_zero]
  have e : (tight A).eraseKey (zeroBand A) (0,false)=anchors A := by
    funext x
    have t := @World.fixedZero _ A x
    simp only [Frame.eraseKey,Frame.key,tight,zeroBand,anchors,A.flip,A.inv,ne_eq,Prod.mk.injEq]
    grind
  have c : (tight A).cost (0,false)=2 := rfl
  have size : card A.toEnum ((tight A).free (zeroBand A) (0,false))=2*twins A := by
    have t : num A.toEnum ((tight A).free (zeroBand A) (0,false))=A.n 0-A.s := by
      unfold World.n World.s num
      rw [←totalSub]
      apply byTerms;intro x _
      have v := @World.fixedZero _ A x
      simp only [Frame.free,Frame.key,tight,zeroBand,Prod.mk.injEq,ind]
      grind
    unfold card;rw [t];have := twinsEq A;omega
  exact (tight A).countKey _ st (0,false) (twins A) size (by rw [e];exact fixedCount A)

def posFact (A : World X) : Nat → Nat
| 0 => 1
| n+1 => fac (sizeAt A ((n:Int)+1)) * posFact A n
def reflected (A : World X) (n : Nat) :=
  2^twins A * fac (twins A) * fac (fixed A) * posFact A n
theorem bandCount (A : World X) (n : Nat) :
    Sized ((tight A).Aut (band A n)) (reflected A n) := by
  induction n with
  | zero =>
    have e : band A 0=zeroBand A := by funext x;apply propext;unfold band zeroBand;omega
    rw [e];simpa [reflected,posFact] using zeroCount A
  | succ n ih =>
    let k : Int × Bool := (n+1,false)
    have c : (tight A).cost k=1 := by
      simp only [Frame.cost,tight,k];split <;> grind
    have st : (tight A).Stable (band A (n+1)) := by
      intro x;change band A _ (A.rev x) ↔ _;unfold band;rw [A.flip];omega
    have e : (tight A).eraseKey (band A (n+1)) k=band A n := by
      funext x
      have t := @World.fixedZero _ A x
      simp only [Frame.eraseKey,Frame.key,tight,band,k,A.flip,A.inv,ne_eq,Prod.mk.injEq]
      grind
    have size : card A.toEnum ((tight A).free (band A (n+1)) k) =
        (tight A).cost k * sizeAt A (n+1) := by
      rw [c,Nat.one_mul]
      have z : (tight A).free (band A (n+1)) k=(fun x => A.wt x=n+1) := by
        funext x;have t := @World.fixedZero _ A x
        simp only [Frame.free,Frame.key,tight,band,k,Prod.mk.injEq]
        grind
      rw [z];rfl
    have v := (tight A).countKey _ st k _ size (e.symm ▸ ih : Sized
      ((tight A).Aut ((tight A).eraseKey (band A (n+1)) k)) (reflected A n))
    simpa only [c,Nat.one_pow,Nat.one_mul,reflected,posFact,Nat.mul_assoc,Nat.mul_comm,
      Nat.mul_left_comm] using v

#print axioms bandCount

def inList (A : World X) (l : List Int) := fun x => A.wt x ∈ l
def allFact (A : World X) (l : List Int) := (l.map (fun i => fac (sizeAt A i))).prod
theorem independent (A : World X) {l : List Int} (nd : l.Nodup) :
    Sized ((loose A).Aut (inList A l)) (allFact A l) := by
  induction l with
  | nil => exact lock (loose A) (inList A []) (by simp [inList])
  | cons i t ih =>
    obtain ⟨d,v⟩ := List.nodup_cons.mp nd
    have st : (loose A).Stable (inList A (i::t)) := fun _ => Iff.rfl
    have e : (loose A).eraseKey (inList A (i::t)) (i,true)=inList A t := by
      funext x
      simp only [Frame.eraseKey,Frame.key,loose,inList,id_eq,List.mem_cons,
        ne_eq,Prod.mk.injEq];grind
    have r : (loose A).free (inList A (i::t)) (i,true)=fun x=> A.wt x=i := by
      funext x;simp [Frame.free,Frame.key,loose,inList];exact Or.inl
    have c : (loose A).cost (i,true)=1 := rfl
    have a : card A.toEnum ((loose A).free (inList A (i::t)) (i,true))=
        (loose A).cost (i,true)*sizeAt A i := by rw [r,c,Nat.one_mul];rfl
    have s := (loose A).countKey _ st (i,true) _ a
      (e.symm ▸ ih v : Sized ((loose A).Aut ((loose A).eraseKey (inList A (i::t)) (i,true))) (allFact A t))
    simpa [allFact,c] using s

theorem every (A : World X) {n : Nat} (l : limit A.n n) (x : X) : band A n x := by
  have t : 0<card A.toEnum (fun z => A.wt z=A.wt x) :=
    (subSize _ _).pos ⟨x,rfl⟩
  change 0 < (A.n (A.wt x)).toNat at t
  unfold band
  apply byContradiction;intro d
  have := l (A.wt x) (by omega)
  omega

def plain (A : World X) (B : World Y) :=
  {u : Bij X Y // ∀ x, B.wt (u.f x)=A.wt x}

variable {A : World X} {B : World Y}
def identify (d : A.Iso B) {n : Nat} (l : limit A.n n) :
    Bij ((tight A).Aut (band A n)) (A.Iso B) where
  f u := World.Iso.chain ⟨u.val,u.property.1,u.property.2.1⟩ d
  g v := ⟨(v.chain d.back).toBij,(v.chain d.back).weight,
    (v.chain d.back).comm,fun x e => False.elim (e (every A l x))⟩
  left u := Subtype.ext (bijExt fun x => d.left (u.val.f x))
  right v := isoExt fun x => d.right (v.f x)
def identifyPlain (d : plain A B) {n : Nat} (l : limit A.n n) :
    Bij ((loose A).Aut (inList A (span n))) (plain A B) where
  f u := ⟨u.val.trans d.val,fun x => (d.property _).trans (u.property.1 x)⟩
  g v := ⟨v.val.trans d.val.symm,fun x => by
    change A.wt (d.val.g (v.val.f x))=A.wt x
    rw [←d.property,d.val.right,v.property],fun _ => rfl,
    fun x e => False.elim (e (spanMem.mpr (every A l x)))⟩
  left u := Subtype.ext (bijExt fun x => d.val.left (u.val.f x))
  right v := Subtype.ext (bijExt fun x => d.val.right (v.val.f x))

theorem countIso (d : A.Iso B) {n : Nat} (l : limit A.n n) :
    Sized (A.Iso B) (reflected A n) :=
  (bandCount A n).byBij (identify d l)
theorem countPlain (d : plain A B) {n : Nat} (l : limit A.n n) :
    Sized (plain A B) (allFact A (span n)) :=
  (independent A (ndSpan n)).byBij (identifyPlain d l)
#print axioms countIso
#print axioms countPlain
end
end OPAC.Fibre
