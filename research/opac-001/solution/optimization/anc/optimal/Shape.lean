import Slack
import Readout
import Necessity
namespace OPAC.Variation.Perm
open OPAC.Steps OPAC.Jumps OPAC.Fibre
noncomputable section
open Classical
set_option linter.unusedSectionVars false
variable {X Y Z Y' Z' : Type} {A : World X} {F : Bij X X} {h : Nat}
variable {B : World Y} {D : World Z} {B' : World Y'} {D' : World Z'}

def Shape (o : Cycle (modulus h)) (j : Int) (b : Bool) :=
  ∀ m, m∈o.xs ↔ m∈paperWord (modulus h) h j b

theorem shapes (big : 1≤h) (o : Cycle (modulus h)) (cap : Fits o (modulus h+1)) :
    ∃ j b, Shape o j b := by
  have hp : 3≤modulus h := by unfold modulus period;omega
  have ne : o.xs≠[] := by have := o.len;intro e;rw [e,List.length_nil] at this;omega
  let a := o.xs.min ne
  have ma : a∈o.xs := List.min_mem ne
  by_cases e : a+modulus h+1∈o.xs
  · refine ⟨a+h+1,true,fun m => ?_⟩
    simpa only [↓reduceIte,paperWord,bentMem hp,show a+h+1-h-1=a by omega] using forced hp cap ma e m
  · have sub (x : Int) (m : x∈o.xs) : Interval (modulus h) a x := by
      have v : a≤x := List.min_le_of_mem m
      have u := cap _ ma x m
      have n : x≠a+modulus h+1 := by rintro rfl;contradiction
      have k : x≠a+modulus h := by
        intro eq;have := sameResidue hp m ma (by rw [eq,Int.add_emod_right]);omega
      unfold Interval;omega
    refine ⟨a+h,false,fun m => ?_⟩
    simp only [paperWord,Bool.false_eq_true,↓reduceIte,Int.add_sub_cancel,straightMem hp]
    refine ⟨sub m,fun w => ?_⟩
    obtain ⟨x,mx,r,_⟩ := transversal hp o m
    have := sub x mx
    have := gap r
    have := gap r.symm
    unfold Interval at *
    rwa [show m=x by omega]

theorem shapeUnique (big : 1≤h) {j k : Int} {b c : Bool}
    (e : ∀ m, m∈paperWord (modulus h) h j b ↔ m∈paperWord (modulus h) h k c) :
    j=k ∧ b=c := by
  have hp : 3≤modulus h := by unfold modulus period;omega
  have ep : modulus h=2*(h:Int)+1 := by unfold modulus period;omega
  have a := e (j-h)
  have u := e (j-h-1)
  have v := e (j+h)
  have w := e (j+h+1)
  have a1 := e (k-h)
  have a2 := e (k-h-1)
  have a3 := e (k+h)
  have a4 := e (k+h+1)
  cases b <;> cases c <;>
    simp only [paperWord,Bool.false_eq_true,↓reduceIte,bentMem hp,straightMem hp,Interval,Exceptional] at * <;> grind

def rr (x : Root A h) : Root A h :=
  ⟨A.rev x.val,by rw [A.flip,←Int.zero_sub];apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp;rw [Int.zero_emod,x.property]⟩
theorem rrInv (x : Root A h) : rr (rr x)=x := Subtype.ext (A.inv _)
theorem atRev (l : Laws A h F) (x : Root A h) (m : Int) (a : m∈(atRoot l x).xs) :
    -m∈(atRoot l (rr x)).xs := by
  obtain ⟨i,u,rfl⟩ := (starts A F x.val (period h) m).mp a
  apply (starts A F _ _ _).mpr
  have e : Fibre.run F.f (A.rev x.val) (period h-i)=A.rev (Fibre.run F.f x.val i) := by
    rw [←reverseRun l x.val i,←runAdd,show i+(period h-i)=period h by omega,l.cycle]
  by_cases z : i=0
  · subst i;exact ⟨0,u,A.flip _⟩
  · exact ⟨_,show period h-i<period h by omega,by rw [←A.flip,←e];rfl⟩

structure Chart (l : Laws A h F) where
  mid : Root A h → Int
  bend : Root A h → Bool
  data : ∀ x, Shape (atRoot l x) (mid x) (bend x)
  flip : ∀ x, mid (rr x)= -mid x
  sym : ∀ x, bend (rr x)=bend x

theorem chartExists (big : 1≤h) (l : Laws A h F) (cap : Spread A F (modulus h+1)) :
    Nonempty (Chart l) := by
  have a (x : Root A h) := shapes big (atRoot l x)
    (fromWords l cap (List.mem_map.mpr ⟨x,(roots A h).full _,rfl⟩))
  let j x := choose (a x)
  let b x := choose (choose_spec (a x))
  have s (x) : Shape (atRoot l x) (j x) (b x) := choose_spec (choose_spec (a x))
  have z (x) : j (rr x)= -j x ∧ b (rr x)=b x := by
    apply shapeUnique big
    intro m
    have hp : 3≤modulus h := by unfold modulus period;omega
    rw [←s,←Int.neg_neg m,←wordReflection hp (by unfold modulus period;omega) (j x) (-m),←s,Int.neg_neg]
    exact ⟨fun u => by simpa [rrInv] using atRev l (rr x) m u,
      fun u => by simpa using atRev l x (-m) u⟩
  exact ⟨⟨j,b,s,fun x => (z x).1,fun x => (z x).2⟩⟩
variable {l : Laws A h F}
def parts (c : Chart l) (b : Bool) : World {x // c.bend x=b} where
  toEnum := restrict (roots A h) _
  wt x := c.mid x.val
  rev x := ⟨rr x.val,(c.sym _).trans x.property⟩
  inv _ := Subtype.ext (rrInv _)
  flip _ := c.flip _
abbrev SplitRow (c : Chart l) := {x // c.bend x=false} ⊕ {x // c.bend x=true}
def joinRow (c : Chart l) : SplitRow c → Root A h := Sum.elim Subtype.val Subtype.val
theorem joinInj (c : Chart l) (x y : SplitRow c) (e : joinRow c x=joinRow c y) : x=y := by
  cases x <;> cases y <;> simp [joinRow] at * <;> grind
theorem joinOnto (c : Chart l) (x : Root A h) : ∃ y, joinRow c y=x := by
  cases e : c.bend x
  · exact ⟨.inl ⟨x,e⟩,rfl⟩
  · exact ⟨.inr ⟨x,e⟩,rfl⟩
theorem joinShape (c : Chart l) (y : SplitRow c) :
    Shape (atRoot l (joinRow c y)) ((mixed (parts c false) (parts c true)).wt y) (isBent y) := by
  cases y with
  | inl x => have v := c.data x.val;rw [x.property] at v;exact v
  | inr x => have v := c.data x.val;rw [x.property] at v;exact v
theorem idxOrigin (l : Laws A h F) (x : Root A h) (i : Idx h) :
    origin l (Fibre.run F.f x.val i.val)=x := congrArg Prod.fst ((indexing l).left (x,i))
theorem idxBack (l : Laws A h F) (x : X) :
    Fibre.run F.f (origin l x).val (point A h x).val=x := (indexing l).right x
theorem originNext (l : Laws A h F) (x : X) : origin l (F.f x)=origin l x := by
  let y := origin l x
  let i := (point A h x).val
  have a : i<period h := (point A h x).property
  have e : F.f x=Fibre.run F.f y.val (i+1) := by rw [ranSucc,idxBack]
  rw [e]
  by_cases v : i+1=period h
  · rw [v,l.cycle];exact idxOrigin l y ⟨0,by omega⟩
  · exact idxOrigin l y ⟨i+1,by unfold period at *;omega⟩
theorem originRev (l : Laws A h F) (x : X) : origin l (A.rev x)=rr (origin l x) := by
  have t (k : Nat) : origin l (Fibre.run F.f (A.rev x) k)=origin l (A.rev x) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [ranSucc,originNext,ih]
  rw [←t (point A h x).val]
  have e := reverseRun l (origin l x).val (point A h x).val
  rw [idxBack] at e
  rw [e]
  exact idxOrigin l (rr (origin l x)) ⟨0,by omega⟩
theorem originalMem (l : Laws A h F) (x : X) : A.wt x ∈ (atRoot l (origin l x)).xs :=
  (starts _ _ _ _ _).mpr ⟨_,(point A h x).property,congrArg _ (idxBack l x)⟩
theorem originalUnique (l : Laws A h F) (x y : X) (e : origin l x=origin l y)
    (m : A.wt x%modulus h=A.wt y%modulus h) : x=y := by
  have d : point A h x=point A h y := by
    apply Subtype.ext;have := pointVal A h x;have := pointVal A h y;omega
  exact ((idxBack l x).symm.trans (by rw [e,d,idxBack]))
theorem restore (big : 1≤h) (l : Laws A h F) (cap : Spread A F (modulus h+1)) :
    ∃ (Y Z : Type) (B : World Y) (D : World Z) (u : A.Iso (deck big B D)), turn u.toBij=F := by
  obtain ⟨c⟩ := chartExists big l cap
  let B := parts c false
  let D := parts c true
  let T := deck big B D
  have existsSlot (x : X) : ∃ y : SplitRow c × Idx h, joinRow c y.1=origin l x ∧ T.wt y=A.wt x := by
    obtain ⟨z,v⟩ := joinOnto c (origin l x)
    have a := joinShape c z
    rw [v] at a
    obtain ⟨i,w⟩ := (offsetSupport big _ _ _).mpr ((a _).mp (originalMem l x))
    exact ⟨(z,i),v,w⟩
  let f x := choose (existsSlot x)
  have row x : joinRow c (f x).1=origin l x := (choose_spec (existsSlot x)).1
  have wt x : T.wt (f x)=A.wt x := (choose_spec (existsSlot x)).2
  have uniq (y z : SplitRow c × Idx h) (e : joinRow c y.1=joinRow c z.1) (v : T.wt y=T.wt z) : y=z := by
    have a := joinInj c _ _ e
    apply Prod.ext a
    change (mixed B D).wt y.1+offset (isBent y.1) y.2=(mixed B D).wt z.1+offset (isBent z.1) z.2 at v
    rw [a] at v
    exact offsetInj big _ _ _ (Int.add_left_cancel v)
  have inj (x y : X) (e : f x=f y) : x=y :=
    originalUnique l _ _ (by rw [←row,←row,e]) (by rw [←wt,←wt,e])
  have onto (y : SplitRow c × Idx h) : ∃ x, f x=y := by
    have a := (joinShape c y.1 (T.wt y)).mpr ((offsetSupport big _ _ _).mp ⟨y.2,rfl⟩)
    obtain ⟨i,m,w⟩ := (starts A F _ _ _).mp a
    refine ⟨_,uniq _ y ?_ ((wt _).trans w)⟩
    rw [row];exact idxOrigin l _ ⟨i,m⟩
  have rev (x : X) : f (A.rev x)=T.rev (f x) := by
    apply uniq
    · rw [row,originRev,←row]
      change _=joinRow c ((mixed B D).rev (f x).1)
      cases (f x).1 <;> rfl
    · rw [wt,A.flip,T.flip,wt]
  let u : A.Iso T := ⟨fromUnique f inj onto,wt,rev⟩
  refine ⟨_,_,B,D,u,bijExt (fun x => ?_)⟩
  have t : f ((turn u.toBij).f x)=((f x).1,next (f x).2) := turnF u.toBij x
  apply originalUnique l
  · rw [originNext,←row,←row,t]
  · have st := (allocateLaws big u).step x
    have e := st.trans (l.step x).symm
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,show A.wt ((turn u.toBij).f x)-A.wt x-(A.wt (F.f x)-A.wt x)=A.wt ((turn u.toBij).f x)-A.wt (F.f x) by omega] at e
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr e
#print axioms restore
