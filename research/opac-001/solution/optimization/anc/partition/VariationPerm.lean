import VariationForced
import IntervalActions

/-! Canonical indexing of an arbitrary reversible permutation by its
vertices of residue zero. No ordering of equal-weight objects is needed. -/
namespace OPAC.Variation.Perm
open OPAC.Fibre OPAC.Steps OPAC.Jumps
noncomputable section
open Classical

variable {X : Type} {A : World X} {F : Bij X X} {h : Nat}

abbrev period (h : Nat) : Nat := 2*h+1
abbrev modulus (h : Nat) : Int := (period h:Int)

structure Laws (A : World X) (h : Nat) (F : Bij X X) : Prop where
  step : ∀ x, (A.wt (F.f x)-A.wt x)%modulus h=1%modulus h
  cycle : ∀ x, Fibre.run F.f x (period h)=x
  flip : ∀ x, F.f (A.rev x)=A.rev (F.g x)

def Scores (A : World X) := A.all.map A.wt

def Cost (A : World X) (F : Bij X X) :=
  Fibre.total A.all (fun x => ((A.wt (F.f x)-A.wt x).natAbs:Int))

def Spread (A : World X) (F : Bij X X) (b : Int) :=
  ∀ x i, A.wt (Fibre.run F.f x i)-A.wt x ≤ b

def Jumps (A : World X) (F : Bij X X) (b : Int) :=
  ∀ x, ((A.wt (F.f x)-A.wt x).natAbs:Int)≤b

theorem stepRun (l : Laws A h F) (x : X) (i : Nat) :
    A.wt (Fibre.run F.f x i)%modulus h=(A.wt x+i)%modulus h := by
  induction i with
  | zero => simp
  | succ i ih =>
    let y := Fibre.run F.f x i
    rw [ranSucc,show A.wt (F.f (Fibre.run F.f x i))=A.wt y+(A.wt (F.f y)-A.wt y) by unfold y;omega,
      Int.add_emod,l.step,show A.wt y%modulus h=(A.wt x+i)%modulus h from ih,←Int.add_emod]
    congr 1;omega

theorem reverseRun (l : Laws A h F) (x : X) (i : Nat) :
    Fibre.run F.f (A.rev (Fibre.run F.f x i)) i=A.rev x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [show i+1=1+i by omega,runAdd]
    rw [show 1+i=i+1 by omega,ranSucc F.f x]
    change Fibre.run F.f (F.f (A.rev (F.f (Fibre.run F.f x i)))) i=_
    rw [l.flip,F.left,ih]

theorem room (h : Nat) : 0<modulus h := by unfold modulus period;omega

def point (A : World X) (h : Nat) (x : X) : Idx h :=
  ⟨(A.wt x%modulus h).toNat,by
    have := Int.emod_lt_of_pos (A.wt x) (room h)
    unfold modulus period at *
    omega⟩

theorem pointVal (A : World X) (h : Nat) (x : X) :
    ((point A h x).val:Int)=A.wt x%modulus h := by
  have := Int.emod_nonneg (A.wt x) (Int.ne_of_gt (room h))
  simp only [point];omega

abbrev Root (A : World X) (h : Nat) := {x : X // A.wt x%modulus h=0}

def roots (A : World X) (h : Nat) : Fibre.Enum (Root A h) where
  all := (A.all.filter (fun x => decide (A.wt x%modulus h=0))).attachWith _
    (fun _ m => of_decide_eq_true (List.mem_filter.mp m).2)
  nodup := ndAttach (A.nodup.sublist List.filter_sublist) _
  full x := (List.mem_attachWith _ _).mpr
    (List.mem_filter.mpr ⟨A.full _,decide_eq_true x.property⟩)

theorem forwardRoot (l : Laws A h F) (x : Root A h) (i : Idx h) :
    A.wt (Fibre.run F.f x.val i.val)%modulus h=i.val := by
  rw [stepRun l,Int.add_emod,x.property,Int.zero_add,Int.emod_emod]
  exact Int.emod_eq_of_lt (by omega) (by have := i.property;unfold modulus period;omega)

def origin (l : Laws A h F) (x : X) : Root A h :=
  ⟨Fibre.run F.f x (period h-(point A h x).val),by
    rw [stepRun l,Int.add_emod,←pointVal,Int.add_emod_emod]
    have g := (point A h x).property
    rw [show ((point A h x).val:Int)+(↑(period h-(point A h x).val):Int)=modulus h by
      unfold modulus period;omega,Int.emod_self]⟩

def indexing (l : Laws A h F) : Bij (Root A h × Idx h) X where
  f r := Fibre.run F.f r.1.val r.2.val
  g x := (origin l x,point A h x)
  left r := by
    rcases r with ⟨y,i⟩
    have q : point A h (Fibre.run F.f y.val i.val)=i := by
      apply Subtype.ext
      have t := pointVal A h (Fibre.run F.f y.val i.val)
      rw [forwardRoot l] at t
      omega
    apply Prod.ext _ q
    apply Subtype.ext
    change Fibre.run F.f (Fibre.run F.f y.val i.val)
      (period h-(point A h (Fibre.run F.f y.val i.val)).val)=y.val
    rw [q,←runAdd,show i.val+(period h-i.val)=period h by
      have := i.property;unfold period;omega,l.cycle]
  right x := by
    change Fibre.run F.f (Fibre.run F.f x (period h-(point A h x).val)) (point A h x).val=x
    rw [←runAdd,show period h-(point A h x).val+(point A h x).val=period h by
      have := (point A h x).property;unfold period;omega,l.cycle]

def startWord (A : World X) (F : Bij X X) (x : X) (n : Nat) :=
  (List.range n).map (fun i => A.wt (Fibre.run F.f x i))

theorem starts (A : World X) (F : Bij X X) (x : X) (n : Nat) (m : Int) :
    m∈startWord A F x n ↔ ∃ i, i<n ∧ A.wt (Fibre.run F.f x i)=m := by
  simp [startWord]

theorem wrap (g : Nat → Int) (n : Nat) (t : g (n+1)=g 0) :
    cyclic ((List.range (n+1)).map g)=
    (List.range (n+1)).map (fun i => g (i+1)-g i) := by
  have a : (((List.range (n+1)).map g).tail++((List.range (n+1)).map g).take 1)=
      (List.range (n+1)).map (fun i => g (i+1)) := by
    conv => lhs;rw [List.range_succ_eq_map]
    conv => rhs;rw [List.range_succ]
    simp [t,Function.comp_def]
  rw [cyclic,a,List.zipWith_map]
  generalize List.range (n+1)=ys
  induction ys with
  | nil => rfl
  | cons y ys ih => simp only [List.zipWith_cons_cons,List.map_cons,ih]

theorem wrapAt (l : Laws A h F) (x : X) :
    cyclic (startWord A F x (period h))=(List.range (period h)).map
      (fun i => A.wt (F.f (Fibre.run F.f x i))-A.wt (Fibre.run F.f x i)) :=
  wrap (fun i => A.wt (Fibre.run F.f x i)) (2*h) (congrArg A.wt (l.cycle x))

def atRoot (l : Laws A h F) (x : Root A h) : Cycle (modulus h) where
  xs := startWord A F x.val (period h)
  len := by simp [startWord,modulus]
  step := by
    rw [wrapAt l]
    intro d m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    exact l.step _
  marked := decide (A.rev x.val=x.val)
  symm := by
    intro b m u
    obtain ⟨i,v,rfl⟩ := (starts _ _ _ _ _).mp u
    rw [←A.flip,starts]
    by_cases e : i=0
    · subst i
      exact ⟨0,v,congrArg A.wt (of_decide_eq_true b).symm⟩
    · refine ⟨period h-i,by omega,?_⟩
      have w := (reverseRun l x.val i).trans (of_decide_eq_true b)
      conv => lhs;rw [←w,←runAdd,show i+(period h-i)=period h by omega,l.cycle]

def extracted (l : Laws A h F) := (roots A h).all.map (atRoot l)

theorem weightList (l : Laws A h F) :
    (weights (extracted l)).Perm (Scores A) := by
  let E := prodEnum (roots A h) (indices h)
  have c := (same (image E (indexing l)) A.toEnum).map A.wt
  have v : weights (extracted l)=(E.all.map (indexing l).f).map A.wt := by
    change weights ((roots A h).all.map (atRoot l))=
      ((pairs (roots A h).all (fun _ => (indices h).all)).map (indexing l).f).map A.wt
    generalize (roots A h).all=ys
    induction ys with
    | nil => simp [weights,pairs]
    | cons y ys ih =>
      change ((atRoot l y).xs ++ weights (ys.map (atRoot l))) =
        ((((indices h).all.map (y,·))++pairs ys (fun _ => (indices h).all)).map
          (indexing l).f).map A.wt
      rw [ih,List.map_append,List.map_append]
      congr 1
      rw [List.map_map,List.map_map]
      exact (List.attachWith_map_val (f:=fun i => A.wt (Fibre.run F.f y.val i)) _).symm
  rw [v]
  exact c

theorem sumAt (l : Laws A h F) (f : X → Int) :
    Fibre.total A.all f=Fibre.total (roots A h).all (fun x =>
      Fibre.total (indices h).all (fun i => f (Fibre.run F.f x.val i.val))) := by
  rw [changeVar (prodEnum (roots A h) (indices h)) A.toEnum (indexing l) f]
  exact pairSum (roots A h).all (fun _ => (indices h).all) (fun t => f ((indexing l).f t))

theorem costWords (l : Laws A h F) : count (extracted l) Variation.total=Cost A F := by
  unfold Cost
  rw [sumAt l]
  change Fibre.total ((roots A h).all.map (atRoot l)) Variation.total=_
  rw [totalMap]
  apply byTerms
  intro x _
  change variation (cyclic (startWord A F x.val (period h)))=_
  rw [wrapAt l,variation,List.map_map]
  exact congrArg List.sum (List.attachWith_map_val
    (f:=fun i => ((A.wt (F.f (Fibre.run F.f x.val i))-A.wt (Fibre.run F.f x.val i)).natAbs:Int)) _).symm

theorem fixedWords (l : Laws A h F) : count (extracted l) flag=A.s := by
  unfold World.s num
  rw [sumAt l]
  change Fibre.total ((roots A h).all.map (atRoot l)) flag=_
  rw [totalMap]
  apply byTerms
  intro x _
  let z : Idx h := ⟨0,by omega⟩
  rw [onePoint (indices h).nodup ((indices h).full z)]
  · change (if decide (A.rev x.val=x.val) then (1:Int) else 0)=ind (A.rev x.val=x.val)
    by_cases e : A.rev x.val=x.val <;> simp [e]
  · intro i _ ne
    apply no
    intro e
    have a := A.flip (Fibre.run F.f x.val i.val)
    rw [e] at a
    have b := forwardRoot l x i
    rw [show A.wt (Fibre.run F.f x.val i.val)=0 by omega,Int.zero_emod] at b
    exact ne (Subtype.ext (show i.val=0 by omega))

/-- Both sides are measured on the same permutation. -/
theorem fromWords (l : Laws A h F) {b : Int} (s : Spread A F b)
    {o : Cycle (modulus h)} (m : o∈extracted l) : Fits o b := by
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
  intro a ma c mc
  obtain ⟨i,u,rfl⟩ := (starts A F x.val (period h) a).mp ma
  obtain ⟨j,v,rfl⟩ := (starts A F x.val (period h) c).mp mc
  by_cases e : i ≤ j
  · have t := s (Fibre.run F.f x.val i) (j-i)
    rw [←runAdd,show i+(j-i)=j by omega] at t
    exact t
  · have t := s (Fibre.run F.f x.val i) (period h+j-i)
    rw [←runAdd,show i+(period h+j-i)=period h+j by omega,runAdd,l.cycle] at t
    exact t

theorem fromJumps (l : Laws A h F) {b : Int} (s : Jumps A F b)
    {o : Cycle (modulus h)} (m : o∈extracted l) : BoundedBy b (cyclic o.xs) := by
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
  change BoundedBy b (cyclic (startWord A F x.val (period h)))
  rw [wrapAt l]
  intro d u
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp u
  exact s _

#print axioms indexing
#print axioms weightList
#print axioms fixedWords
#print axioms costWords
#print axioms fromWords
#print axioms fromJumps
end
end OPAC.Variation.Perm
