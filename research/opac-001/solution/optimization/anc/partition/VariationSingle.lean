import VariationPowers

/-! One distinguished orbit. Apart from its two endpoints, the
centred word has the ordinary offsets. Both inward shifts by p at the
ends and a general interval stride are allowed. -/
namespace OPAC.Variation.Perm
open OPAC.Fibre OPAC.Port
noncomputable section
open Classical
variable {X Y : Type} {A : World X} {B : World Y} {F : Bij X X} {h : Nat} {b R : Int}

def dot : World Unit where
  all := [()]
  nodup := by simp
  full x := by simp
  wt _ := 0
  rev := id
  inv _ := rfl
  flip _ := rfl

def wing (r : Int) (i : Idx h) : Int :=
  if i.val=0 then (h:Int)+1+r else
  if i.val=2*h then -((h:Int)+1+r) else (i.val:Int)-h

theorem wingFlip (big : 2≤h) (r : Int) (i : Idx h) :
    wing r (backwards i)= -wing r i := by
  have := i.property
  simp only [backwards,wing]
  grind

theorem wingStep (big : 2≤h) (q : R%modulus h=0) (i : Idx h) :
    (wing R (next i)-wing R i)%modulus h=1%modulus h := by
  have v (j : Idx h) : wing R j%modulus h=offset true j%modulus h := by
    simp only [wing,offset,Bool.true_and,beq_iff_eq]
    split
    · rw [Int.add_emod,q,Int.add_zero,Int.emod_emod]
    · split
      · rw [show -((h:Int)+1+R)= -↑h-1-R by omega,Int.sub_emod,q,Int.sub_zero,Int.emod_emod]
      · rfl
  rw [Int.sub_emod,v,v,←Int.sub_emod,offsetMove big]

def rowWeight (B : World Y) (b r : Int) (y : Y ⊕ Unit) (i : Idx h) :=
  Sum.elim (fun z => B.wt z+shift h b i.val) (fun _ => wing r i*b) y

def singleDeck (big : 2≤h) (B : World Y) (b r : Int) :
    World ((Y ⊕ Unit) × Idx h) where
  toEnum := (slots (mixed B dot) h b).toEnum
  rev := (slots (mixed B dot) h b).rev
  inv := (slots (mixed B dot) h b).inv
  wt p := rowWeight B b r p.1 p.2
  flip p := by
    rcases p with ⟨y|z,i⟩
    · exact (slots B h b).flip (y,i)
    · change wing r (backwards i)*b= -(wing r i*b)
      rw [wingFlip big,Int.neg_mul]

theorem singleFixed (big : 2≤h) (B : World Y) (b r : Int) :
    (singleDeck big B b r).s=B.s+1 := by
  change (slots (mixed B dot) h b).s=_
  rw [slotsFixed]
  rw [←slotsFixed (mixed B dot) h 1]
  change (deck big B dot).s=_
  rw [deckFixed]
  simp [dot,World.s,num,Fibre.total]

def shell (h : Nat) (b r m : Int) :=
  Fibre.total (indices h).all (fun i => ind (wing r i*b=m))

theorem singleHist (big : 2≤h) (B : World Y) (b r m : Int) :
    (singleDeck big B b r).n m=expand h b B.n m+shell h b r m := by
  change Fibre.total (pairs (mixed B dot).all (fun _ => (indices h).all))
      (fun t => ind (rowWeight B b r t.1 t.2=m))=_
  rw [pairSum,mixedTotal,←slotsHist]
  congr 1
  · exact (pairSum B.all (fun _ => (indices h).all)
      (fun t => ind (B.wt t.1+shift h b t.2.val=m))).symm
  · simp only [dot,Fibre.step,Fibre.empty,Int.add_zero]
    rfl

theorem shellExpansion (big : 2≤h) (b r m : Int) :
    shell h b r m=expand h b (delta 0) m+
      restoreTerm (((h:Int)+1+r)*b) (h*b) m := by
  let d := fun i : Idx h => ind (wing r i*b=m)-ind (shift h b i.val=m)
  let lo : Idx h := ⟨0,by omega⟩
  let hi : Idx h := ⟨2*h,by omega⟩
  let g := fun i => if i=lo then d i else 0
  let w := fun i => if i=hi then d i else 0
  have q : lo≠hi := by intro t;have := congrArg Subtype.val t;simp [lo,hi] at this;omega
  have k (i : Idx h) : d i=g i+w i := by
    by_cases l : i=lo
    · subst i;simp [g,w,q]
    by_cases u : i=hi
    · subst i;simp [g,w,Ne.symm q]
    have a : i.val≠0 := fun e => l (Subtype.ext e)
    have c : i.val≠2*h := fun e => u (Subtype.ext e)
    simp [g,w,l,u,d,wing,a,c,shift]
  have e : expand h b (delta 0) m=
      Fibre.total (indices h).all (fun i => ind (shift h b i.val=m)) := by
    have a : expand h b (delta 0) m=
        Fibre.total (indices h).all (fun i => delta 0 (m-shift h b i.val)) :=
      congrArg List.sum (List.attachWith_map_val (f:=fun i => delta 0 (m-shift h b i)) _).symm
    rw [a]
    apply byTerms
    intro i _
    apply congrArg ind;apply propext;omega
  have v : shell h b r m-expand h b (delta 0) m=Fibre.total (indices h).all d := by
    rw [e,shell,←totalSub]
  rw [byTerms _ (fun i _ => k i),totalAdd,
    onePoint (indices h).nodup ((indices h).full lo) g (fun _ _ ne => ite_eq_right ne),
    onePoint (indices h).nodup ((indices h).full hi) w (fun _ _ ne => ite_eq_right ne)] at v
  have t : wing r lo=(h:Int)+1+r := by simp [wing,lo]
  have a : wing r hi= -((h:Int)+1+r) := by unfold wing;split <;> grind
  have s : shift h b lo.val= -(h*b) := by simp [shift,lo,Int.neg_mul]
  have j : shift h b hi.val=h*b := by unfold shift;rw [show (hi.val:Int)-h=h by simp [hi];omega]
  simp only [g,w,d,↓reduceIte,t,a,s,j,Int.neg_mul] at v
  unfold restoreTerm
  omega

/-- Coefficient criterion after deleting the distinguished orbit. -/
structure SingleInput (A : World X) (h : Nat) (b R : Int) (C : Int → Int) : Prop where
  fin : finite C
  NN : ∀ i,0≤C i
  symm : ∀ i,C (-i)=C i
  split : ∀ m,A.n m=expand h b C m+shell h b R m
  active : 1≤A.s
  cap : A.s≤C 0+1

theorem singleAllocate (big : 2≤h) {C : Int → Int} (s : SingleInput A h b R C) :
    ∃ (Y : Type) (B : World Y), Nonempty (A.Iso (singleDeck big B b R)) := by
  obtain ⟨N,l⟩ := s.fin
  have pos := s.NN 0
  let D := centers l s.symm (C 0).toNat
  have u : D.n=C := centersHist _ _ _ s.NN
  have z : D.s=C 0 := by
    unfold D
    rw [centersFixed _ _ _ (by omega) rfl];omega
  have e : A.n=(singleDeck big D b R).n := by
    funext i;rw [singleHist,u,s.split]
  have p := centralParity e
  rw [singleFixed,z] at p
  have w := s.active
  have v := s.cap
  let E := centers l s.symm (A.s-1).toNat
  refine ⟨Copy C,E,⟨World.classify _ _ ?_ ?_⟩⟩
  · funext i
    rw [singleHist,show E.n=C from centersHist _ _ _ s.NN,s.split]
  · rw [singleFixed,show E.s=(A.s-1).toNat from centersFixed _ _ _ (by omega) (by omega)]
    omega

theorem getSlot {P : Type} (d : Bij X (P × Idx h)) (x y : X)
    (a : (d.f x).1=(d.f y).1) :
    ∃ i : Idx h, Fibre.run (turn d).f x i.val=y := by
  let j := (d.f x).2.val
  let k := (d.f y).2.val
  have u : j<period h := (d.f x).2.property
  have w : k<period h := (d.f y).2.property
  let i : Idx h := ⟨if j≤k then k-j else period h+k-j,by unfold period at *;split <;> omega⟩
  refine ⟨i,inject d ?_⟩
  have t := turnIndex d x i.val
  refine Prod.ext (t.1.trans a) (Subtype.ext ?_)
  rw [t.2]
  change (j+i.val)%period h=k
  unfold i
  dsimp only
  split
  · rw [show j+(k-j)=k by omega,Nat.mod_eq_of_lt w]
  · rw [show j+(period h+k-j)=k+period h by omega,Nat.add_mod_right,Nat.mod_eq_of_lt w]

theorem singleLaw (big : 2≤h) (q : R%modulus h=0) (d : A.Iso (singleDeck big B 1 R)) :
    Laws A h (turn d.toBij) := by
  refine ⟨?_,fun x => (exactPeriod _ _ _).mpr (Nat.mod_self _),?_⟩
  · intro x
    rw [←d.weight,←d.weight x]
    change ((singleDeck big B 1 R).wt (d.toBij.f ((turn d.toBij).f x))-
      (singleDeck big B 1 R).wt (d.toBij.f x))%modulus h=_
    rw [turnF]
    simp only [singleDeck]
    cases e : (d.f x).1 with
    | inl y =>
      simp only [rowWeight,Sum.elim_inl,shift,Int.mul_one]
      rw [show ∀ v j k : Int,v+j-(v+k)=j-k by intros;omega]
      exact offsetMove big false _
    | inr z =>
      simp only [rowWeight,Sum.elim_inr,Int.mul_one]
      exact wingStep big q _
  · intro x
    apply inject d.toBij
    rw [turnF,d.comm,d.comm,turnG]
    exact Prod.ext rfl (nextRev _)

theorem oneDefect (big : 2≤h) (u : 0≤R) (q : R%modulus h=0)
    (d : A.Iso (singleDeck big B 1 R)) :
    Exceptions (singleLaw big q d)=1 := by
  let l := singleLaw big q d
  let i : Idx h := ⟨h,by omega⟩
  let y := d.g (Sum.inr (),i)
  have t : d.f y=(Sum.inr (),i) := d.right _
  have v : A.wt y=0 := by
    rw [←d.weight,t]
    change wing R i*1=0
    unfold wing
    simp only [i]
    split <;> try split
    all_goals omega
  let z : Root A h := ⟨y,by rw [v,Int.zero_emod]⟩
  change Fibre.total ((roots A h).all.map (atRoot l)) exceptional=1
  rw [totalMap,onePoint (roots A h).nodup ((roots A h).full z)]
  · have get (j : Idx h) : wing R j∈(atRoot l z).xs := by
      let x := d.g (Sum.inr (),j)
      have a : d.f x=(Sum.inr (),j) := d.right _
      obtain ⟨k,e⟩ := getSlot d.toBij y x (by change (d.f y).1=(d.f x).1;rw [t,a])
      rw [show (atRoot l z).xs=startWord A (turn d.toBij) y (period h) by rfl,starts]
      refine ⟨k.val,k.property,?_⟩
      rw [e,←d.weight,a]
      exact Int.mul_one _
    have a := get ⟨0,by omega⟩
    have b := get ⟨2*h,by omega⟩
    unfold exceptional
    rw [ite_eq_right]
    intro f
    have w := f _ b _ a
    simp [wing,modulus,period] at w
    omega
  · intro x _ ne
    have a : (d.f x.val).1≠Sum.inr () := by
      intro b
      obtain ⟨k,e⟩ := getSlot d.toBij y x.val (by change (d.f y).1=(d.f x.val).1;rw [t,b])
      have p := forwardRoot l z k
      change A.wt (Fibre.run (turn d.toBij).f y k.val)%modulus h=k.val at p
      rw [e,x.property] at p
      rw [show k.val=0 by omega,ranZero] at e
      exact ne (Subtype.ext e.symm)
    obtain ⟨j,w⟩ : ∃ j, (d.f x.val).1=Sum.inl j := by
      cases e : (d.f x.val).1 with
      | inl j => exact ⟨j,rfl⟩
      | inr t => cases t;contradiction
    have bound (m : Int) (s : m∈(atRoot l x).xs) :
        B.wt j-h≤m ∧ m≤B.wt j+h := by
      obtain ⟨k,_,rfl⟩ := (starts A (turn d.toBij) x.val (period h) m).mp s
      have r := (turnIndex d.toBij x.val k).1.trans w
      rw [←d.weight]
      change B.wt j-h ≤ rowWeight B 1 R _ _ ∧ rowWeight B 1 R _ _≤B.wt j+h
      rw [r]
      have z := (d.f (Fibre.run (turn d.toBij).f x.val k)).2.property
      simp [rowWeight,shift]
      omega
    apply ite_eq_left
    intro c m f g
    have := bound c m
    have := bound f g
    unfold modulus period
    omega

#print axioms shellExpansion
#print axioms singleAllocate
#print axioms singleLaw
#print axioms oneDefect
end
end OPAC.Variation.Perm
