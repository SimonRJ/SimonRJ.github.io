import Advance
import CrankWorld
namespace OPAC.Engine
open OPAC.Port OPAC.Fibre OPAC.PartitionDP
noncomputable section
open Classical
variable {n : Nat}
def world (r : Bool) (v : 2≤n) := if r then Crank.rankWorld n else Crank.ordinary v
def path (r : Bool) (x : Part n) := raw r n x.val
def accepts (r : Bool) (k : Key) (x : Part n) := path r x ∈ PartitionDP.fibre r n k.w k.mode

theorem inject (r : Bool) (v : 2≤n) (x y : Part n) (e : path r x=path r y) : x=y := by
  apply Subtype.ext
  have a := (codec r n x.val x.property.1 x.property.2 v).2.2.1
  have b := (codec r n y.val y.property.1 y.property.2 v).2.2.1
  unfold path at e
  rw [e,b] at a;exact a.symm

theorem pathCount (r : Bool) (v : 2≤n) (k : Key) :
    num (world r v).toEnum (accepts r k)=((PartitionDP.fibre r n k.w k.mode).length:Int) := by
  rw [numLen]
  let l := (world r v).all.filter fun x => decide (accepts r k x)
  have d : l.Nodup := (world r v).nodup.filter _
  have e : (l.map (path r)).Perm (PartitionDP.fibre r n k.w k.mode) := by
    apply (List.perm_ext_iff_of_nodup (ndmap d (inject r v)) (uniquePaths _ _ _ _)).mpr
    intro p
    constructor
    · intro a
      obtain ⟨x,m,rfl⟩ := List.mem_map.mp a
      have u : accepts r k x := of_decide_eq_true (List.mem_filter.mp m).2
      exact u
    · intro a
      obtain ⟨x,h,s,g⟩ := validFibre k a
      refine List.mem_map.mpr ⟨⟨x,h,s⟩,List.mem_filter.mpr ⟨(world r v).full _,?_⟩,g⟩
      apply decide_eq_true
      exact (show raw r n x ∈ _ by rw [g];exact a)
  have h := e.length_eq;rw [List.length_map] at h
  exact congrArg Int.ofNat h

theorem pathWt (r : Bool) (v : 2≤n) (x : Part n) :
    score r (path r x)=(world r v).wt x := by
  rw [path,rawWeight _ _ _ x.property.1 v]
  cases r
  · exact Crank.loadCrank _
  · rfl
theorem pathRev (r : Bool) (v : 2≤n) (x : Part n) :
    path r ((world r v).rev x)=RankPath.swap (path r x) := by
  cases r
  · have u : Crank.Data.encode (Crank.I v x).val=(Crank.Data.encode x.val).reflect :=
      congrArg Subtype.val (Crank.readI v x)
    change raw false n (Crank.I v x).val=_
    simp [path,raw,u,CrankPath.mirror,CrankPath.flip,RankPath.swap]
    exact (zipSwap _ _).symm
  · exact RankPath.mirror n x.val x.property.1

theorem pathCons (r : Bool) (v : 2≤n) (x : Part n) : ∃ a b q, path r x=(a,b)::q := by
  have h : path r x≠[] := (codec r n x.val x.property.1 x.property.2 v).1
  cases z : path r x with
  | nil => exact (h z).elim
  | cons u p => exact ⟨u.1,u.2,p,rfl⟩

theorem acceptsIff (r : Bool) (v : 2≤n) (x : Part n) (k : Key) (a b : Nat) (p : Word)
    (e : path r x=(a,b)::p) :
    accepts r k x ↔ (world r v).wt x=k.w ∧ CrankPath.scan k.mode p := by
  have u := pathWt r v x
  rw [e] at u
  unfold accepts;rw [e]
  constructor
  · intro m
    refine ⟨u.symm.trans (rootWeight (k:=k) m),?_⟩
    cases r
    · obtain ⟨z,t,_⟩ := (fibreSpec _ _ _ _ _ _).mp m
      have hv : 0<b := by simp [root] at t;omega
      exact ((CrankPath.rootSpec _ _ _ _ _ _ hv).mp m).2.2.2.2.2.1
    · exact ((RankPath.rootSpec _ _ _ _ _ _).mp m).2.2.2.2
  · rintro ⟨t,s⟩
    apply member ⟨x.val,x.property.1,x.property.2,e⟩ v k _ s
    cases r <;> simp [score] at u ⊢ <;> omega
end
end OPAC.Engine
