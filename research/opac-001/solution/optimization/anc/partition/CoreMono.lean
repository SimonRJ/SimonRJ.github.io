import CoreSurplus
import CoreLocalStep
namespace OPAC.Core.Charges.Comp.LP
open Odd

def fly (x : Obj) := Odd.step true x.1 x.2
theorem fly_iff {p : Bool} {j t : Int} {x : Obj} (v : IsPart x.2) :
    ValidObj p false j t (fly x) ↔ ValidObj (!p) false j (t-1) x := by
  constructor
  · rintro ⟨_,e,g⟩
    have a := move_valid (p:=p) (a:=false) (j:=bg (!p) false x.1) (t:=wt x+1) (x:=x)
      ⟨v,rfl,by omega⟩ (by simp)
    exact ⟨v,a.2.1.symm.trans e,by change wt (fly x)=_ at g;have z : wt (fly x)=wt x+1 := a.2.2; omega⟩
  · exact fun h => move_valid h (by simp)

open Classical in
noncomputable def surplus (p : Bool) (j t : Int) :=
  (pool p false j t).filter (fun z => decide (spare z))

theorem surplus_mem {p : Bool} {j t : Int} {x : Obj} :
    x∈surplus p j t ↔ ValidObj p false j t x ∧ spare x := by
  simp only [surplus,List.mem_filter,pool_mem,decide_eq_true_eq]

theorem surplus_nd (p : Bool) (j t : Int) : (surplus p j t).Nodup :=
  List.Pairwise.filter _ (pool_nd p false j t)

theorem surplus_len (p : Bool) (j t : Int) :
    ((surplus p j t).length : Int)=if p then B j t else C j t := by
  classical
  have d : ((pool (!p) false j (t-1)).map fly).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (pool_nd ..)
    intro x y u v ne e
    obtain ⟨a,b⟩ := step_inj (m:=true) (y:=x.1) (z:=y.1) (pool_mem.mp u).1 (pool_mem.mp v).1 e
    exact ne (Prod.ext a b)
  have l : ((pool (!p) false j (t-1)).map fly).Perm
      ((pool p false j t).filter (fun z => decide (¬spare z))) := by
    apply (List.perm_ext_iff_of_nodup d (List.Pairwise.filter _ (pool_nd ..))).mpr
    intro x
    rw [List.mem_map,List.mem_filter,pool_mem,decide_eq_true_eq]
    constructor
    · rintro ⟨y,m,rfl⟩
      have v := pool_mem.mp m
      exact ⟨(fly_iff v.1).mpr v,fun e => no_step y v.1 _ e rfl⟩
    · rintro ⟨v,e⟩
      obtain ⟨y,q,k⟩ := inverseRoute e
      refine ⟨y,pool_mem.mpr ((fly_iff q).mp ?_),k⟩
      change ValidObj _ _ _ _ (Odd.step true _ _)
      rw [k];exact v
  have z := (List.filter_append_perm (fun x => decide (spare x)) (pool p false j t)).length_eq
  have w := l.length_eq
  rw [List.length_map] at w
  rw [List.length_append] at z
  simp only [decide_not] at w
  rw [←w] at z
  have m : ((surplus p j t).length:Int)=((pool p false j t).length:Int)-
      ((pool (!p) false j (t-1)).length:Int) := by unfold surplus;omega
  rw [m,pool_len,pool_len]
  cases p <;> rfl

theorem increasing (p : Bool) (j t : Int) :
    (surplus p j t).length≤(surplus p j (t+10)).length := by
  have d : ((surplus p j t).map advance).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (surplus_nd ..)
    intro x y u v ne e
    obtain ⟨a,b⟩ := surplus_mem.mp u
    obtain ⟨c,f⟩ := surplus_mem.mp v
    exact ne (advance_inj a.1 c.1 b f e)
  rw [←List.length_map (f:=advance)]
  apply length_mono d (surplus_nd ..)
  intro x m
  obtain ⟨y,u,rfl⟩ := List.mem_map.mp m
  obtain ⟨a,b⟩ := surplus_mem.mp u
  exact surplus_mem.mpr (advance_spec a b)

theorem bm (j t : Int) : B j t≤B j (t+10) := by
  have a := Int.ofNat_le.mpr (increasing true j t)
  rw [surplus_len,surplus_len] at a;exact a
theorem cm (j t : Int) : C j t≤C j (t+10) := by
  have a := Int.ofNat_le.mpr (increasing false j t)
  rw [surplus_len,surplus_len] at a;exact a

#print axioms bm
#print axioms cm
end OPAC.Core.Charges.Comp.LP
