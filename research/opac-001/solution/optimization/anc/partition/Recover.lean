import IntervalActions

/-! Recover every interval by its unique top, without a prior assignment
of labels to the orbits. -/
namespace OPAC.Fibre
noncomputable section
open Classical
variable {X Y Z : Type} {A : World X} {h : Nat} {b : Int} {u : Bij X X}

def restrict (a : Enum X) (P : X → Prop) : Enum {x // P x} where
  all := (a.all.filter (fun x => decide (P x))).attachWith P
    (fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2)
  nodup := ndAttach (a.nodup.filter _) _
  full x := (List.mem_attachWith _ _).mpr
    (List.mem_filter.mpr ⟨a.full _,decide_eq_true x.property⟩)
theorem restrictSize (a : Enum X) (P : X → Prop) :
    ((restrict a P).all.length:Int)=num a P := by simp [restrict,numLen]

def fromUnique (f : X → Y) (inj : ∀ x y, f x = f y → x=y)
    (onto : ∀ y, ∃ x, f x=y) : Bij X Y where
  f := f
  g y := choose (onto y)
  left _ := inj _ _ (choose_spec (onto _))
  right y := choose_spec (onto y)

abbrev Top (A : World X) (b : Int) (u : Bij X X) := {x // isDrop A b u x}
def readRow (u : Bij X X) (y : X) (i : Nat) := run u.f (u.f y) i
theorem readEq (u : Bij X X) (y : X) (i : Nat) :
    readRow u y i=run u.f y (i+1) := by
  rw [Nat.add_comm i,runAdd];rfl

def Closes (h : Nat) (u : Bij X X) := ∀ x, run u.f x (2*h+1)=x
theorem closes (s : Laws A h b u) : Closes h u :=
  fun _ => (s.2.1 _ _).mpr (Nat.mod_self _)
theorem last (c : Closes h u) (y : X) : readRow u y (2*h) = y := (readEq _ _ _).trans (c y)

theorem hasTop (pb : 0<b) (c : Closes h u) (x : X) :
    ∃ i, i≤2*h ∧ isDrop A b u (run u.f x i) := by
  apply Classical.byContradiction; intro d
  have up (i : Nat) (e : i≤2*h+1) : A.wt (run u.f x i) = A.wt x + i*b := by
    induction i with
    | zero => simp
    | succ i ih =>
      have t : A.wt (u.f (run u.f x i))=A.wt (run u.f x i)+b :=
        Classical.byContradiction fun q => d ⟨i,by omega,q⟩
      rw [ranSucc,t,ih (by omega),Int.natCast_succ,Int.add_mul,Int.one_mul,Int.add_assoc]
  have v := up _ (Nat.le_refl _)
  rw [c] at v
  have := Int.mul_pos (show 0<((2*h+1:Nat):Int) by omega) pb
  omega

theorem uphill (pb : 0<b) (s : Short A h b u) (x : X) (k : Nat) :
    A.wt (run u.f x k) ≤ A.wt x+k*b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ranSucc,Int.natCast_succ,Int.add_mul,Int.one_mul]
    have := widthPos h pb
    rcases s (run u.f x k) with e|e <;> omega

theorem rowWeight (pb : 0<b) (s : Short A h b u) (c : Closes h u)
    (y : Top A b u) (i : Nat) (e : i≤2*h) :
    A.wt (readRow u y.val i) = A.wt y.val - (2*(h:Int))*b + i*b := by
  have v := uphill pb s (u.f y.val) i
  have w := uphill pb s (readRow u y.val i) (2*h-i)
  have t := (s y.val).resolve_left y.property
  have k : run u.f (readRow u y.val i) (2*h-i) = y.val := by
    unfold readRow;rw [←runAdd,Nat.add_sub_of_le e];exact last c _
  rw [k,Int.natCast_sub e,Int.sub_mul,Int.natCast_mul,show ((2:Nat):Int)=2 from rfl] at w
  simp only [width,Int.add_mul,Int.one_mul] at t
  unfold readRow at *
  omega
theorem onlyLast (pb : 0<b) (s : Short A h b u) (c : Closes h u)
    (y : Top A b u) (i : Nat) (e : i≤2*h) :
    isDrop A b u (readRow u y.val i) ↔ i=2*h := by
  constructor
  · intro d
    apply Classical.byContradiction; intro no
    apply d
    change A.wt (readRow u y.val (i+1))=_
    rw [rowWeight pb s c y _ (by omega),rowWeight pb s c y _ e,
      Int.natCast_succ,Int.add_mul,Int.one_mul,Int.add_assoc]
  · rintro rfl
    rw [last c];exact y.property
def decode (u : Bij X X) (p : Top A b u × Idx h) :=
  readRow u p.1.val p.2.val

theorem decodeOrder (pb : 0<b) (s : Short A h b u) (c : Closes h u)
    (p q : Top A b u × Idx h) (e : decode u p=decode u q) (le : p.2.val≤q.2.val) :
    p=q := by
  have l := q.2.property
  have t := congrArg (fun x => run u.f x (2*h-q.2.val)) e
  simp only [decode,readRow,←runAdd,Nat.add_sub_of_le (show q.2.val≤2*h by omega)] at t
  change readRow u p.1.val _ = readRow u q.1.val (2*h) at t
  rw [last c] at t
  have v := (onlyLast pb s c p.1 (p.2.val+(2*h-q.2.val)) (by omega)).mp
    (by rw [t];exact q.1.property)
  rw [v,last c] at t
  exact Prod.ext (Subtype.ext t) (Subtype.ext (by omega))

def rows (pb : 0<b) (s : Short A h b u) (c : Closes h u) :
    Bij (Top A b u × Idx h) X :=
  fromUnique (decode u) (fun p q e => by
    rcases Nat.le_total p.2.val q.2.val with v | v
    · exact decodeOrder pb s c p q e v
    · exact (decodeOrder pb s c q p e.symm v).symm)
    (fun x => by
      obtain ⟨i,le,d⟩ := hasTop (A:=A) pb c x
      refine ⟨(⟨_,d⟩,⟨2*h-i,by omega⟩),?_⟩
      simp only [decode,readEq,←runAdd,←Nat.add_assoc,Nat.add_sub_of_le le,c x])

theorem topFlip (s : Laws A h b u) (y : Top A b u) :
    u.f (A.rev (u.f y.val)) = A.rev y.val := by rw [s.2.2,u.left]

def mate (s : Laws A h b u) (y : Top A b u) : Top A b u :=
  ⟨A.rev (u.f y.val), by
    unfold isDrop
    rw [topFlip s,A.flip,A.flip]
    have v := y.property
    unfold isDrop at v;omega⟩

def orbitWorld (s : Laws A h b u) : World (Top A b u) where
  toEnum := restrict A.toEnum _
  wt y := A.wt y.val-h*b
  rev := mate s
  inv y := by
    apply Subtype.ext
    simp only [mate,topFlip s,A.inv]
  flip y := by
    have t := (s.1 y.val).resolve_left y.property
    simp only [mate,A.flip,t,width,Int.add_mul,Int.one_mul,Int.mul_assoc]
    omega

theorem readRev (s : Laws A h b u) (y : Top A b u) (i : Nat) (e : i≤2*h) :
    readRow u (mate s y).val i=A.rev (readRow u y.val (2*h-i)) := by
  induction i with
  | zero =>
    rw [Nat.sub_zero,last (closes s)]
    exact topFlip s _
  | succ i ih =>
    change u.f (readRow u (mate s y).val i)=_
    rw [ih (by omega), s.2.2,show 2*h-i=2*h-(i+1)+1 by omega]
    unfold readRow;rw [ranSucc,u.left]

def recover (pb : 0<b) (s : Laws A h b u) : (slots (orbitWorld s) h b).Iso A where
  toBij := rows pb s.1 (closes s)
  weight p := by
    change A.wt (readRow u p.1.val p.2.val) =
      A.wt p.1.val-h*b+shift h b p.2.val
    have z := p.2.property
    rw [rowWeight pb s.1 (closes s) p.1 _ (by omega)]
    simp only [shift,Int.sub_mul,Int.mul_assoc];omega
  comm p := by
    have t := readRev s p.1 (backwards p.2).val (Nat.le_of_lt_succ (backwards p.2).property)
    rw [show 2*h-(backwards p.2).val=p.2.val by unfold backwards;have := p.2.property;dsimp;omega] at t
    exact t

theorem readNext (c : Closes h u) (y : X) (i : Idx h) :
    readRow u y (next i).val=u.f (readRow u y i.val) := by
  simp only [next]
  split
  · next e => rw [e,last c];rfl
  · rfl

theorem recoverTurn (pb : 0<b) (s : Laws A h b u) :
    (turn (recover pb s).back.toBij).f=u.f := by
  funext x
  let r := rows pb s.1 (closes s)
  change decode u ((r.g x).1,next (r.g x).2) = u.f x
  unfold decode
  rw [readNext (closes s)]
  exact congrArg u.f (r.right x)

theorem fullConjugacy {v : Bij X X} (pb : 0<b) (s : Laws A h b u) (t : Laws A h b v) :
    ∃ r : A.Iso A, ∀ x, r.f (u.f x) = v.f (r.f x) := by
  have z := conjugacy pb (recover pb s).back (recover pb t).back
  rw [recoverTurn,recoverTurn] at z
  exact z

/-- Even if a period is not prescribed, polynomial divisibility is necessary. -/
theorem forcedQuotient (pb : 0<b) (s : Short A h b u) :
    ∃ C, finite C ∧ A.n = expand h b C ∧ ∀ j, 0≤C j := by
  let C := fun m => drops A b u (m+h*b)
  have v : finite C := by
    obtain ⟨k,l⟩ := dropsFinite A u b
    exact ⟨k+((h:Int)*b).natAbs,fun _ e => l _ (by omega)⟩
  have n : ∀ j, 0≤C j := fun _ => numPos _ _
  have fe : finite (expand h b C) := by
    obtain ⟨k,l⟩ := v
    refine ⟨k+((h:Int)*b).natAbs,fun i e => ?_⟩
    have v0 : expand h b C i = total (List.range (2*h+1)) (fun _ => 0) := by
      apply byTerms
      intro j hj
      have jj := List.mem_range.mp hj
      have up := Int.mul_le_mul_of_nonneg_right (show (j:Int)-h≤h by omega) (Int.le_of_lt pb)
      have dn := Int.mul_le_mul_of_nonneg_right (show -(h:Int)≤(j:Int)-h by omega) (Int.le_of_lt pb)
      rw [Int.neg_mul] at dn
      exact l _ (by unfold shift;omega)
    rw [v0,totalConst,Int.mul_zero]
  refine ⟨C,v,diffUnique pb (bounded A) fe ?_,n⟩
  intro m
  rw [difference]
  have c := conserve s (m-b)
  rw [Int.sub_add_cancel] at c
  unfold C
  have z : m+h*b+h*b=m-b+width h b := by
    simp only [width,Int.add_mul,Int.one_mul,Int.mul_assoc];omega
  rw [z,show m+h*b-width h b+h*b=m-b by omega]
  omega
#print axioms fullConjugacy
#print axioms forcedQuotient
end
end OPAC.Fibre
