import VariationDurfee
import MixedDurfeeProduct

/-! Relate the coefficient recurrence to literal Durfee coordinates.
The positive and negative multiplicity vectors may have different
lengths until we have removed the two new factors. -/
namespace OPAC.Durfee
noncomputable section
open Dissect
open Classical

def hw (a b : Nat) (m n : Int) (x : Code) : Int :=
  if x.1.length=a ∧ x.2.length=b ∧ diff x=m ∧ (mass x.1:Int)+mass x.2=n then 1 else 0

def vectorCount (a b : Nat) (m n : Int) := evalZ (hw a b m n)

theorem finiteHw (a b : Nat) (m n : Int) : finite (hw a b m n) := by
  have hp (k : Nat) : properS (span k) (fun x => (mass x:Int)) := by
    have e : price 1 1=(fun x => (mass x:Int)) := by funext x;simp [price]
    rw [←e];exact priceProper 1 1 (by decide) (by decide) k
  refine ((sumProper _ _ _ _ (hp a) (hp b)).2 n).sub ?_
  intro x h
  unfold hw at h
  split at h
  · rename_i t
    exact ⟨⟨t.1,t.2.1⟩,Int.le_of_eq t.2.2.2⟩
  · contradiction

theorem reindexHw {X : Type} (f : X → Int) (h : finite f)
    (u v : X → X) (l : ∀ x,v (u x)=x)
    (r : ∀ y,f y≠0 → u (v y)=y) :
    evalZ f=evalZ (fun x => f (u x)) := by
  rw [evalZ,dite_eq_left h]
  exact pull _ (Pick.noRepeat _) f u v l (fun x t => (enumMem _ _).mpr t) (fun y _ => r y)

theorem vectorSwap (a b : Nat) (m n : Int) :
    vectorCount a b m n=vectorCount b a (-m) n := by
  unfold vectorCount
  rw [reindexHw _ (finiteHw a b m n) Prod.swap Prod.swap (by simp) (by simp)]
  apply extEval
  rintro ⟨u,v⟩
  simp only [hw,diff,Prod.fst_swap,Prod.snd_swap]
  grind

theorem massLast (u : Shape) (k : Nat) :
    mass (u++[k])=mass u+(u.length+1)*k := by
  induction u with
  | nil => simp [mass]
  | cons x u ih =>
    rw [List.cons_append,mass,mass.eq_2 x u,ih,List.sum_cons,List.sum_cons,
      List.sum_append,List.sum_singleton,List.length_cons]
    grind

theorem ends (u : Shape) (h : u≠[]) : ∃ v k, u=v++[k] := by
  cases t : u.reverse with
  | nil => simp at t;contradiction
  | cons k v => exact ⟨v.reverse,k,by rw [←List.reverse_reverse u,t,List.reverse_cons]⟩

def tip (u : Shape) := u.reverse.headD 0
def stem (u : Shape) := u.reverse.tail.reverse

@[simp] theorem tipLast (u : Shape) (k : Nat) : tip (u++[k])=k := by simp [tip]
@[simp] theorem stemLast (u : Shape) (k : Nat) : stem (u++[k])=u := by simp [stem]

def appendZ (x : Code) : Code := (x.1++[0],x.2)
def startZ (x : Code) : Code := (stem x.1,x.2)
def alter (g : Nat → Nat) (x : Code) : Code :=
  if x.1=[] then x else (stem x.1++[g (tip x.1)],x.2)

@[simp] theorem alterLast (g : Nat → Nat) (u v : Shape) (k : Nat) :
    alter g (u++[k],v)=(u++[g k],v) := by simp [alter]

theorem alterBack (x : Code) : alter Nat.pred (alter Nat.succ x)=x := by
  rcases x with ⟨u,v⟩
  by_cases h : u=[]
  · subst u;rfl
  · obtain ⟨w,k,rfl⟩ := ends u h
    simp

def chooseHw (a b : Nat) (m n : Int) (p : Nat → Prop) (x : Code) :=
  if p (tip x.1) then hw a b m n x else 0

theorem finiteChoose (a b : Nat) (m n : Int) (p : Nat → Prop) :
    finite (chooseHw a b m n p) := by
  refine (finiteHw a b m n).sub ?_
  intro x h
  unfold chooseHw at h
  split at h
  · exact h
  · contradiction

theorem finalZero (a b : Nat) (m n : Int) :
    evalZ (chooseHw (a+1) b m n (·=0))=vectorCount a b m n := by
  rw [reindexHw _ (finiteChoose _ _ _ _ _) appendZ startZ]
  · apply extEval
    rintro ⟨u,v⟩
    simp [appendZ,chooseHw,hw,diff,massLast]
    rfl
  · rintro ⟨u,v⟩
    simp [appendZ,startZ]
  · rintro ⟨u,v⟩ h
    by_cases t : u=[]
    · subst u;simp [chooseHw,hw] at h
    · obtain ⟨w,k,rfl⟩ := ends u t
      have e : k=0 := by
        apply Classical.byContradiction
        intro q
        simp [chooseHw,q] at h
      simp [appendZ,startZ,e]

theorem finalPositive (a b : Nat) (m n : Int) :
    evalZ (chooseHw (a+1) b m n (·≠0))=vectorCount (a+1) b (m-1) (n-(a+1:Int)) := by
  rw [reindexHw _ (finiteChoose _ _ _ _ _) (alter Nat.succ) (alter Nat.pred) alterBack]
  · apply extEval
    rintro ⟨u,v⟩
    by_cases t : u=[]
    · subst u;simp [chooseHw,hw,alter,tip]
    · obtain ⟨w,k,rfl⟩ := ends u t
      simp [chooseHw,hw,diff,massLast,Nat.mul_succ,Int.natCast_add]
      split <;> split <;> omega
  · rintro ⟨u,v⟩ h
    by_cases t : u=[]
    · subst u;simp [alter]
    · obtain ⟨w,k,rfl⟩ := ends u t
      have e : k≠0 := by
        intro q
        simp [chooseHw,q] at h
      rw [alterLast,alterLast,Nat.succ_pred_eq_of_pos (show 0<k by omega)]

theorem vectorStep (a b : Nat) (m n : Int) :
    vectorCount a b m n=vectorCount (a+1) b m n-vectorCount (a+1) b (m-1) (n-(a+1:Int)) := by
  have w := evalLinear 1 1 _ _ (finiteChoose (a+1) b m n (·=0)) (finiteChoose (a+1) b m n (·≠0))
  rw [finalZero,finalPositive] at w
  have e : vectorCount (a+1) b m n =
      evalZ (fun x => 1*chooseHw (a+1) b m n (·=0) x+1*chooseHw (a+1) b m n (·≠0) x) := by
    apply extEval
    intro x
    by_cases z : tip x.1=0 <;> simp [chooseHw,z]
  rw [e,w]
  omega

theorem vectorStepR (a b : Nat) (m n : Int) :
    vectorCount a b m n=vectorCount a (b+1) m n-vectorCount a (b+1) (m+1) (n-(b+1:Int)) := by
  rw [vectorSwap,vectorStep,vectorSwap (b+1) a (-m),vectorSwap (b+1) a (-m-1),
    Int.neg_neg,show -(-m-1)=m+1 by omega]

theorem vectorRec (d : Nat) (m n : Int) :
    vectorCount d d m n=vectorCount (d+1) (d+1) m n-
      vectorCount (d+1) (d+1) (m-1) (n-(d+1:Int))-
      vectorCount (d+1) (d+1) (m+1) (n-(d+1:Int))+
      vectorCount (d+1) (d+1) m (n-2*(d+1:Int)) := by
  rw [vectorStep,vectorStepR (d+1) d m n,vectorStepR (d+1) d (m-1),Int.sub_add_cancel,
    show n-(d+1:Int)-(d+1:Int)=n-2*(d+1:Int) by omega]
  omega

theorem vectorLow (a b : Nat) (m n : Int) (h : n<0) :
    vectorCount a b m n=0 := by
  unfold vectorCount
  rw [←evaluate _ [] (by simp)]
  · rfl
  · intro x e
    unfold hw at e
    split at e <;> omega

theorem vectorBase (m n : Int) :
    vectorCount 0 0 m n=(if m=0 ∧ n=0 then 1 else 0) := by
  unfold vectorCount
  rw [←evaluate _ [([],[])] (by simp)]
  · simp [hw,total,diff,mass,eq_comm]
  · rintro ⟨u,v⟩ e
    simp [hw] at e
    simp [e.1,e.2.1]

def delta (d : Nat) (m n : Int) := vectorCount d d m n-vectorCount d d (m+1) n

theorem deltaRec (d : Nat) (m n : Int) :
    delta d m n=delta (d+1) m n-delta (d+1) (m-1) (n-(d+1:Int))-
      delta (d+1) (m+1) (n-(d+1:Int))+delta (d+1) m (n-2*(d+1:Int)) := by
  unfold delta
  rw [vectorRec d m n,vectorRec d (m+1) n,Int.sub_add_cancel,Int.add_sub_cancel]
  omega

theorem deltaMinus (d m : Nat) (n : Int) : delta d (m-1:Int) n=
    if m=0 then -delta d 0 n else delta d (↑(m-1:Nat)) n := by
  cases m with
  | zero =>
    simp [delta]
    have w := vectorSwap d d 1 n
    omega
  | succ m => simp

theorem deltaSpec : (fun (d m : Nat) n => delta d m n)=DZ := by
  apply uniqueD
  · intro d m n h
    simp only [delta,vectorLow _ _ _ n h,Int.sub_self]
  · intro m n
    simp only [delta,vectorBase]
    split <;> repeat' first | split | omega
  · intro d m n
    rw [deltaRec,deltaMinus]
    simp

#print axioms vectorRec
#print axioms deltaSpec
end
end OPAC.Durfee
