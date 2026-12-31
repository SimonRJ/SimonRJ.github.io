import VariationAttain
import VariationPerm

/-! A mixed slot world for ordinary intervals and E words. Index
zero has the smallest residue in centred coordinates. Thus in an E
word only the first and last representative change. -/
namespace OPAC.Variation.Perm
open OPAC.Fibre OPAC.Steps
noncomputable section
open Classical

variable {X Y Z : Type} {h : Nat}

def offset (b : Bool) (i : Idx h) : Int :=
  if b && i.val==0 then (h:Int)+1
  else if b && i.val==2*h then -(h:Int)-1
  else (i.val:Int)-h

theorem offsetFlip (big : 1≤h) (b : Bool) (i : Idx h) :
    offset b (backwards i)= -offset b i := by
  have := i.property
  cases b <;> simp [offset,backwards] <;> grind

theorem offsetRange (b : Bool) (i : Idx h) :
    -(h:Int)-1 ≤ offset b i ∧ offset b i ≤ (h:Int)+1 := by
  have := i.property
  unfold offset;split <;> try split
  all_goals omega

theorem offsetStep (big : 1≤h) (b : Bool) (i : Idx h) :
    offset b (next i)-offset b i=
      if b then
        if i.val=2*h then modulus h+1
        else if i.val=0 ∨ i.val+1=2*h then 1-modulus h else 1
      else if i.val=2*h then 1-modulus h else 1 := by
  have := i.property
  cases b <;> simp [offset,next,modulus,period] <;> grind

theorem offsetMove (big : 1≤h) (b : Bool) (i : Idx h) :
    (offset b (next i)-offset b i)%modulus h=1%modulus h := by
  rw [offsetStep big]
  split
  · split
    · rw [Int.add_comm,Int.add_emod_right]
    · split
      · exact Int.sub_emod_right _ _
      · rfl
  · split
    · exact Int.sub_emod_right _ _
    · rfl

theorem offsetInj (big : 1≤h) (b : Bool) (i j : Idx h)
    (u : offset b i=offset b j) : i=j := by
  have := i.property
  have := j.property
  apply Subtype.ext
  cases b <;> simp [offset] at u <;> grind

theorem offsetSupport (big : 1≤h) (b : Bool) (j m : Int) :
    (∃ i : Idx h, j+offset b i=m) ↔ m∈paperWord (modulus h) h j b := by
  have hp : 3≤modulus h := by unfold modulus period;omega
  cases b
  · simp only [paperWord,Bool.false_eq_true,↓reduceIte,straightMem hp,Interval,
      offset,Bool.false_and,modulus,period]
    constructor
    · rintro ⟨i,e⟩;have := i.property;omega
    · intro w;exact ⟨⟨(m-j+h).toNat,by omega⟩,by simp;omega⟩
  · simp only [paperWord,↓reduceIte,bentMem hp,Exceptional]
    unfold modulus period
    constructor
    · rintro ⟨i,e⟩
      have := i.property
      simp [offset] at e
      split at e <;> try split at e
      all_goals omega
    · rintro (e|e|e)
      · exact ⟨⟨2*h,by omega⟩,by simp [offset];omega⟩
      · exact ⟨⟨0,by omega⟩,by simp [offset];omega⟩
      · let i : Idx h := ⟨(m-j+h).toNat,by omega⟩
        have u : i.val≠0 := by unfold i;simp;omega
        have v : i.val≠2*h := by unfold i;simp;omega
        exact ⟨i,by simp [offset,u,v];unfold i;simp;omega⟩

theorem offsetCount (big : 1≤h) (b : Bool) (j m : Int) :
    Fibre.total (indices h).all (fun i => ind (j+offset b i=m)) =
    if m∈paperWord (modulus h) h j b then 1 else 0 := by
  by_cases w : m∈paperWord (modulus h) h j b
  · rw [ite_eq_left w]
    obtain ⟨i,t⟩ := (offsetSupport big b j m).mpr w
    rw [onePoint (indices h).nodup ((indices h).full i),yes t]
    intro k _ ne
    exact no (fun e => ne (offsetInj big b k i (by omega)))
  · have u (i : Idx h) : j+offset b i≠m := fun e => w ((offsetSupport big b j m).mp ⟨i,e⟩)
    rw [ite_eq_right w];simp [u,totalConst]

def mixed (B : World Y) (D : World Z) : World (Y ⊕ Z) where
  all := B.all.map Sum.inl ++ D.all.map Sum.inr
  full y := by cases y <;> simp [B.full,D.full]
  nodup := by
    rw [List.nodup_append]
    refine ⟨ndmap B.nodup (fun _ _ e => Sum.inl.inj e),
      ndmap D.nodup (fun _ _ e => Sum.inr.inj e),?_⟩
    intro a m c n e
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp n
    contradiction
  wt := Sum.elim B.wt D.wt
  rev := Sum.map B.rev D.rev
  inv x := by cases x <;> simp [B.inv,D.inv]
  flip x := by cases x <;> simp [B.flip,D.flip]

def isBent : Y ⊕ Z → Bool := Sum.elim (fun _ => false) (fun _ => true)

theorem mixedTotal (B : World Y) (D : World Z) (f : Y ⊕ Z → Int) :
    Fibre.total (mixed B D).all f=
    Fibre.total B.all (fun y => f (.inl y))+Fibre.total D.all (fun z => f (.inr z)) := by
  simp [Fibre.total,mixed,List.sum_append,Function.comp_def]

def deck (big : 1≤h) (B : World Y) (D : World Z) : World ((Y ⊕ Z) × Idx h) where
  toEnum := (slots (mixed B D) h 1).toEnum
  rev := (slots (mixed B D) h 1).rev
  inv := (slots (mixed B D) h 1).inv
  wt a := (mixed B D).wt a.1+offset (isBent a.1) a.2
  flip a := by
    change (mixed B D).wt ((mixed B D).rev a.1)+
      offset (isBent ((mixed B D).rev a.1)) (backwards a.2)=_
    have v : isBent ((mixed B D).rev a.1)=isBent a.1 := by cases a.1 <;> rfl
    rw [v,offsetFlip big,World.flip]
    omega

theorem deckFixed (big : 1≤h) (B : World Y) (D : World Z) :
    (deck big B D).s=B.s+D.s := by
  change (slots (mixed B D) h 1).s=_
  rw [slotsFixed]
  change Fibre.total (mixed B D).all (fun x => ind ((mixed B D).rev x=x))=_
  rw [mixedTotal]
  congr 1
  · apply byTerms
    intro x _
    simp [mixed]
  · apply byTerms
    intro x _
    simp [mixed]

theorem deckHist (big : 1≤h) (B : World Y) (D : World Z) (m : Int) :
    (deck big B D).n m=expand h 1 B.n m+
      (expand h 1 D.n (m+1)-expand h 1 D.n m+expand h 1 D.n (m-1)) := by
  have hp : 3≤modulus h := by unfold modulus period;omega
  have eq : modulus h=2*(h:Int)+1 := by unfold modulus period;omega
  rw [←straightHist hp eq,←bentHist hp eq]
  change Fibre.total (pairs (mixed B D).all (fun _ => (indices h).all))
    (fun a => ind ((mixed B D).wt a.1+offset (isBent a.1) a.2=m)) =
    Fibre.total (B.all.map (unitWord hp eq B false)) (hit m)+
    Fibre.total (D.all.map (unitWord hp eq D true)) (hit m)
  rw [pairSum,mixedTotal,totalMap,totalMap]
  congr 1
  · apply byTerms;intro y _;exact offsetCount big false (B.wt y) m
  · apply byTerms;intro z _;exact offsetCount big true (D.wt z) m

private def pulse (h : Nat) (k : Nat) (a : Int) (i : Idx h) : Int :=
  if i.val=k then a else 0

private theorem pulseSum (a : Int) (k : Nat) (v : k < 2*h+1) :
    Fibre.total (indices h).all (pulse h k a)=a := by
  rw [onePoint (indices h).nodup ((indices h).full ⟨k,v⟩)]
  · simp [pulse]
  · intro i _ ne
    exact ite_eq_right (fun q => ne (Subtype.ext q))

theorem indexLength (h : Nat) : ((indices h).all.length:Int)=modulus h := by
  simp [indices,modulus,period]

def edgePrice (b : Bool) (i : Idx h) : Int :=
  (offset b (next i)-offset b i).natAbs

theorem straightPrice (big : 1≤h) :
    Fibre.total (indices h).all (edgePrice false)=2*(modulus h-1) := by
  have w (i : Idx h) : edgePrice false i=1+pulse h (2*h) (modulus h-2) i := by
    unfold edgePrice pulse
    rw [offsetStep big]
    simp only [Bool.false_eq_true,↓reduceIte]
    have hp := room h
    split <;> omega
  rw [byTerms _ (fun i _ => w i),totalAdd,totalConst,indexLength,pulseSum _ _ (by omega)]
  omega

theorem bentPrice (big : 1≤h) :
    Fibre.total (indices h).all (edgePrice true)=4*(modulus h-1) := by
  have w (i : Idx h) : edgePrice true i=1+pulse h (2*h) (modulus h) i+
      pulse h 0 (modulus h-2) i+pulse h (2*h-1) (modulus h-2) i := by
    unfold edgePrice pulse
    rw [offsetStep big]
    simp only [↓reduceIte]
    have hp := room h
    have v := i.property
    split <;> repeat' first | split | omega
  rw [byTerms _ (fun i _ => w i),totalAdd,totalAdd,totalAdd,totalConst,indexLength,
    pulseSum _ _ (by omega),pulseSum _ _ (by omega),pulseSum _ _ (by omega)]
  omega

theorem rowPrice (big : 1≤h) (B : World Y) (D : World Z) :
    Fibre.total (deck big B D).all (fun t =>
      (((deck big B D).wt (t.1,next t.2)-(deck big B D).wt t).natAbs:Int)) =
    2*(modulus h-1)*((B.all.length:Int)+D.all.length+D.all.length) := by
  have v (t : (Y ⊕ Z) × Idx h) :
      (((deck big B D).wt (t.1,next t.2)-(deck big B D).wt t).natAbs:Int)=
      edgePrice (isBent t.1) t.2 := by simp [edgePrice,deck];omega
  rw [byTerms _ (fun t _ => v t)]
  change Fibre.total (pairs (mixed B D).all (fun _ => (indices h).all))
      (fun t => edgePrice (isBent t.1) t.2)=_
  rw [pairSum,mixedTotal]
  change Fibre.total B.all (fun _ => Fibre.total (indices h).all (edgePrice false))+
    Fibre.total D.all (fun _ => Fibre.total (indices h).all (edgePrice true))=_
  rw [straightPrice big,bentPrice big,totalConst,totalConst]
  grind

#print axioms offsetMove
#print axioms deckFixed
#print axioms deckHist
#print axioms rowPrice
end
end OPAC.Variation.Perm
