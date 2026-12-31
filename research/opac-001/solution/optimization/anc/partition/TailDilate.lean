import TailWorld

/-! Two copies of all partitions of r fit in the repeated-maximum
partitions of t provided t≥2r+12. Delete the first row, discard all
ones, and increase the other parts by two. The top two parts record
the old width. A pair of threes distinguishes the two copies. -/
namespace OPAC.Tail
open OPAC.Port

def packedRows (x : Shape) := (cut x).map (·+3)
def retained (x : Shape) := (x.filter fun i => decide (4≤i)).map (·-3)

theorem appendSpec {x y : Shape} {b : Nat} (u : Valid b x) (v : Wall 3 y) :
    Wall (b+3) (x.map (·+3) ++ y) ∧
    (x.map (·+3) ++ y).sum=x.sum+3*x.length+y.sum ∧
    (x.map (·+3) ++ y).count 3=y.count 3 ∧
    retained (x.map (·+3) ++ y)=x := by
  induction x generalizing b with
  | nil =>
    have e : y.filter (fun i => decide (4≤i))=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro i h
      obtain ⟨t,r⟩ := List.mem_filter.mp h
      have g := absent v.1 (i:=i) (by have := of_decide_eq_true r;omega)
      exact (Nat.ne_of_gt (List.count_pos_iff.mpr t)) g
    exact ⟨liftWall v (by omega),by simp,by simp,by simp [retained,e]⟩
  | cons k l ih =>
    obtain ⟨p,h,g⟩ := u
    obtain ⟨a,c,d,e⟩ := ih g
    rw [List.map_cons,List.cons_append]
    refine ⟨addRow a (by omega) (by omega),?_,?_,?_⟩
    · rw [List.sum_cons,c,List.sum_cons,List.length_cons];omega
    · rw [List.count_cons,d,ite_eq_right (by simp;omega),Nat.add_zero]
    · rw [retained,List.filter_cons,ite_eq_left (by simp;omega),List.map_cons]
      unfold retained at e
      rw [e,Nat.add_sub_cancel]

def marker (q r : Nat) : Shape :=
  List.replicate (q+r%2) 3 ++ List.replicate (r/2-r%2) 2

theorem markerSpec (q r : Nat) (h : 2≤r) : Wall 3 (marker q r) ∧
    (marker q r).sum=3*q+r ∧ (marker q r).count 3 /2=(q+r%2)/2 := by
  have u (k : Nat) : Wall 3 (List.replicate k 2) := by
    simpa using addCopies (x:=[]) (a:=2) (b:=3) k
      ⟨trivial,by simp⟩ (by decide) (by decide)
  refine ⟨addCopies _ (u _) (Nat.le_refl _) (by decide),?_,?_⟩
  · rw [marker,List.sum_append,List.sum_replicate_nat,List.sum_replicate_nat]
    omega
  · simp [marker,List.count_append,List.count_replicate]

def dilate (t bit : Nat) (x : Shape) : Shape :=
  let w := width x+2
  let data := packedRows x.tail
  let r := t - (2*w + data.sum + 6*bit)
  w::w::(data ++ marker (2*bit) r)

def retract (n : Nat) (z : Shape) : Shape × Nat :=
  let w := width z-2
  let y := z.tail.tail
  let x := retained y
  (w::pad (n-w-x.sum) x, y.count 3/2)

theorem dilateSpec {n t : Nat} (hn : 1≤n) (ht : 2*n+12≤t) (bit : Nat) (hb : bit≤1)
    (x : Shape) (h : x∈parts n) :
    dilate t bit x∈targets t ∧ retract n (dilate t bit x)=(x,bit) := by
  obtain ⟨v,e⟩ := (partsEq _ _).mp h
  cases x with
  | nil => simp at e;omega
  | cons a l =>
    have p : 0<a := v.1
    obtain ⟨u,w,b,k⟩ := cutSpec v.2.2
    rw [List.sum_cons] at e
    let data := packedRows l
    have cost : data.sum=(cut l).sum+3*(cut l).length := by
      have y := (appendSpec u (y:=[]) ⟨trivial,by simp⟩).2.1
      simpa [data,packedRows] using y
    have lm := lengthSum u
    let r := t - (2*(a+2)+data.sum+6*bit)
    have room : 2≤r := by unfold r;omega
    obtain ⟨wall,wt,m⟩ := markerSpec (2*bit) r room
    obtain ⟨q,s,c,f⟩ := appendSpec u wall
    rw [show a-1+3=a+2 by omega] at q
    have g := addRow (addRow q (Nat.le_refl _) (by omega)) (Nat.le_refl _) (by omega)
    let z := (a+2)::(a+2)::(data++marker (2*bit) r)
    change z∈targets t ∧ retract n z=(a::l,bit)
    refine ⟨memTargets.mpr ⟨g.1,?_,g.2,_,_,rfl⟩,?_⟩
    · unfold z
      rw [List.sum_cons,List.sum_cons,List.sum_append,wt]
      unfold r at room ⊢
      omega
    · change ((a+2-2)::pad (n-(a+2-2)-(retained (data++marker (2*bit) r)).sum)
        (retained (data++marker (2*bit) r)),(data++marker (2*bit) r).count 3/2) = (a::l,bit)
      change retained (data++marker (2*bit) r)=cut l at f
      change (data++marker (2*bit) r).count 3=(marker (2*bit) r).count 3 at c
      rw [Nat.add_sub_cancel,c,m,f,show n-a-(cut l).sum=l.length by omega,k,
        show (2*bit+r%2)/2=bit by omega]

theorem twicePartitions (n t : Nat) (hn : 1≤n) (ht : 2*n+12≤t) :
    2*P n≤(targets t).length := by
  have d (b : Nat) (l : b≤1) : ((parts n).map (dilate t b)).Nodup := by
    apply ndMap (ndParts _)
    intro x vx y vy e
    have z := (dilateSpec hn ht b l x vx).2
    rw [e,(dilateSpec hn ht b l y vy).2] at z
    exact (Prod.mk.inj z).1.symm
  have u : ((parts n).map (dilate t 0) ++ (parts n).map (dilate t 1)).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨d 0 (by decide),d 1 (by decide),?_⟩
    intro a ha b hb
    obtain ⟨x,vx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,vy,rfl⟩ := List.mem_map.mp hb
    intro e
    have z := (dilateSpec hn ht 0 (by decide) x vx).2
    rw [e,(dilateSpec hn ht 1 (by decide) y vy).2] at z
    simp at z
  have l := u.length_le_of_subset (l₂:=targets t) (by
    intro y h
    rcases List.mem_append.mp h with a|a
    · obtain ⟨x,v,rfl⟩ := List.mem_map.mp a
      exact (dilateSpec hn ht 0 (by decide) x v).1
    · obtain ⟨x,v,rfl⟩ := List.mem_map.mp a
      exact (dilateSpec hn ht 1 (by decide) x v).1)
  rw [List.length_append,List.length_map,List.length_map] at l
  rw [P,Nat.two_mul]
  exact l

#print axioms dilateSpec
#print axioms twicePartitions
end OPAC.Tail
