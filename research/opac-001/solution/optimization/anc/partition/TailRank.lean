import TailBound
import ModifiedRank

/-! Exact high-rank multiplicities on the actual partition lists.
The deletion and insertion maps identify the ordinary rank fibre with
the partitions having no ones. The modified counts agree away from
the two extreme positive ranks in the range considered here. -/
namespace OPAC.Tail
open OPAC.Port

def rankRows (N m : Nat) := (parts N).filter fun x => decide (rank x=m)
def adjusted (N m : Nat) := (parts N).filter fun x => decide (Modified.M N x=m)
def a (N m : Nat) : Int := (adjusted N m).length
def ordinary (N m : Nat) : Int := (rankRows N m).length

theorem memRankRows {N m : Nat} {x : Shape} :
    x∈rankRows N m ↔ IsPart x ∧ x.sum=N ∧ rank x=m := by
  simp [rankRows,partsEq,and_assoc]

theorem memAdjusted {N m : Nat} {x : Shape} :
    x∈adjusted N m ↔ IsPart x ∧ x.sum=N ∧ Modified.M N x=m := by
  simp [adjusted,partsEq,and_assoc]

theorem ndRankRows (N m : Nat) : (rankRows N m).Nodup :=
  List.Pairwise.filter _ (ndParts N)

theorem ndAdjusted (N m : Nat) : (adjusted N m).Nodup :=
  List.Pairwise.filter _ (ndParts N)

def removeRow (x : Shape) := x.tail.map Nat.succ
def insertRow (m : Nat) (y : Shape) := (m+y.length+1)::cut y

theorem stripSpec {x : Shape} {b : Nat} (v : Valid b x) :
    Valid (b+1) (x.map Nat.succ) ∧ 1∉x.map Nat.succ ∧
    (x.map Nat.succ).sum = x.sum+x.length ∧ cut (x.map Nat.succ)=x := by
  induction x generalizing b with
  | nil => exact ⟨trivial,by simp,rfl,rfl⟩
  | cons k l ih =>
    obtain ⟨p,h,g⟩ := v
    obtain ⟨w,r,s,e⟩ := ih g
    rw [List.map_cons]
    refine ⟨⟨by omega,by omega,w⟩,?_,?_,?_⟩
    · intro q; exact (show 1≠k.succ by omega) ((List.mem_cons.mp q).resolve_right r)
    · rw [List.sum_cons,List.sum_cons,s,List.length_cons];omega
    · rw [cut,ite_eq_right (by omega),Nat.succ_sub_one,e]

theorem stripBack {x : Shape} {b : Nat} (v : Valid b x) (e : 1∉x) :
    (cut x).length=x.length ∧ (cut x).map Nat.succ=x := by
  induction x generalizing b with
  | nil => exact ⟨rfl,rfl⟩
  | cons k l ih =>
    obtain ⟨p,h,g⟩ := v
    have z : 1≠k := fun u => e (List.mem_cons.mpr (.inl u))
    obtain ⟨a,c⟩ := ih g (fun u => e (List.mem_cons.mpr (.inr u)))
    rw [cut,ite_eq_right (by omega),List.length_cons,a,List.length_cons,
      List.map_cons,c,show (k-1).succ=k by omega]
    exact ⟨rfl,rfl⟩

theorem removeSpec {N m : Nat} {x : Shape} (n : 0<N) (v : x∈rankRows N m) :
    removeRow x ∈ bare (N-1-m) ∧ insertRow m (removeRow x)=x := by
  obtain ⟨u,e,r⟩ := memRankRows.mp v
  cases x with
  | nil => simp at e;omega
  | cons k l =>
    obtain ⟨b,h,g,z⟩ := stripSpec u.2.2
    rw [List.sum_cons] at e
    simp [rank] at r
    have t : k=m+l.length+1 := by omega
    change l.map Nat.succ ∈ bare (N-1-m) ∧ insertRow m (l.map Nat.succ)=k::l
    refine ⟨memBare.mpr ⟨(cap b).1,by omega,h⟩,?_⟩
    rw [insertRow,List.length_map,z,← t]

theorem widthSum (x : Shape) : width x≤x.sum := by
  cases x with
  | nil => exact Nat.le_refl _
  | cons a xs => exact Nat.le_add_right _ _

theorem insertSpec {N m : Nat} {y : Shape} (h : N/2≤m) (l : m<N)
    (v : y∈bare (N-1-m)) :
    insertRow m y ∈ rankRows N m ∧ removeRow (insertRow m y)=y := by
  obtain ⟨u,e,r⟩ := memBare.mp v
  obtain ⟨w,_,s,_⟩ := cutSpec (xs:=y) u
  obtain ⟨b,c⟩ := stripBack u r
  have q := widthSum y
  have t : Valid (m+y.length+1) (cut y) := mono w (by omega)
  refine ⟨memRankRows.mpr ⟨⟨by omega,Nat.le_refl _,t⟩,?_,?_⟩,c⟩
  · rw [insertRow,List.sum_cons];omega
  · simp [rank,insertRow,b];omega

theorem highRank (N m : Nat) (h : N/2≤m) (l : m<N) :
    ordinary N m=(bare (N-1-m)).length := by
  have u : ((rankRows N m).map removeRow).Nodup := by
    apply ndMap (ndRankRows _ _)
    intro x hx y hy eq
    have b := (removeSpec (by omega) hx).2
    rw [eq,(removeSpec (by omega) hy).2] at b
    exact b.symm
  have w := List.perm_ext_iff_of_nodup u (ndBare (N-1-m))
  have t := w.mpr (by
    intro y
    rw [List.mem_map]
    constructor
    · rintro ⟨x,v,rfl⟩
      exact (removeSpec (by omega) v).1
    · intro v
      exact ⟨_,insertSpec h l v⟩)
  have e := t.length_eq
  rw [List.length_map] at e
  exact congrArg Int.ofNat e

theorem highOrdinary (N m : Nat) (h : N/2≤m) (b : m+4≤N) :
    ordinary N m - ordinary N (m+1) = g (N-1-m) := by
  have d := secondDifference (N-1-m) (by omega)
  have t := targetCount (N-1-m-1) (by omega)
  rw [show N-1-m-1+1=N-1-m by omega] at t
  rw [highRank N m h (by omega),highRank N (m+1) (by omega) (by omega),
    show N-1-(m+1)=N-1-m-1 by omega]
  unfold g
  omega

theorem unchanged (N m : Nat) (b : m+3≤N) : adjusted N m=rankRows N m := by
  apply List.filter_congr
  intro x v
  have hr := (conjugation _ ((partsEq _ _).mp v).1).2.1
  have row : rank [N]=(N:Int)-1 := rfl
  unfold Modified.M
  by_cases r : x=[N]
  · rw [ite_eq_left r,r,row]
    simp [show (N:Int)-2≠m by omega,show (N:Int)-1≠m by omega]
  rw [ite_eq_right r]
  by_cases c : conjugate x=[N]
  · rw [c,row] at hr
    rw [ite_eq_left c]
    simp [show (2:Int)-N≠m by omega,show rank x≠m by omega]
  rw [ite_eq_right c]

theorem highModified (N m : Nat) (h : N/2≤m) (b : m+4≤N) :
    a N m - a N (m+1) = g (N-1-m) := by
  unfold a
  rw [unchanged N m (by omega),unchanged N (m+1) (by omega)]
  exact highOrdinary N m h b

#print axioms highRank
#print axioms highOrdinary
#print axioms highModified
end OPAC.Tail
